"""Exact zero-loss check for the two-time-direction theorem in Article A.

Run with Python 3.10+ and NumPy. The scan covers q=3, n=2. Its inputs
are every pair (M,D) with a nonnegative integer matrix M whose row and
column sums are D, for D=1,...,6, plus the example with D=12. The kernel
is L=M/D. Distinct denominators can represent the same kernel. Only
matrices with connected bipartite support enter the zero-loss tests.

A finite test of exact equality does not establish a uniform lower bound.
"""

from collections import Counter
from itertools import product
from math import factorial

import numpy as np


if not __debug__:
    raise RuntimeError("Run without -O so that the checks are enabled.")


def balanced_tables():
    """Choose one ordering of the three classes by first occurrence."""
    tables = np.array(
        [w for w in product(range(3), repeat=9)
         if w.count(0) == w.count(1) == 3 and list(dict.fromkeys(w)) == [0, 1, 2]],
        dtype=np.int64,
    )
    assert tables.shape == (280, 9)
    # C[t,x,a] indicates the output label a for input word x in table t.
    C = np.eye(3, dtype=np.int64)[tables]
    # Two tables give a bijection exactly when each pair of classes
    # has intersection of size one. Quotient by swapping the two sites.
    overlap = C.transpose(0, 2, 1)[:, None] @ C[None, :]
    pairs = np.argwhere(np.all(overlap == 1, axis=(2, 3)))
    pairs = pairs[pairs[:, 0] < pairs[:, 1]]
    assert pairs.shape == (5040, 2)
    assert len(pairs) * 2 * factorial(3) ** 2 == factorial(9)
    # Loss and distance are invariant under separate output relabelings
    # and site permutations. Only one pair in this list has distance zero.
    coordinates = ((0, 0, 0, 1, 1, 1, 2, 2, 2), (0, 1, 2, 0, 1, 2, 0, 1, 2))
    identity = sorted(next(i for i, x in enumerate(tables) if tuple(x) == row)
                      for row in coordinates)
    trivial = (pairs == identity).all(axis=1)
    assert trivial.sum() == 1
    left, right = pairs[~trivial].T
    assert len(left) == len(right) == 5039
    return C, left, right


def kernels():
    """The upper left 2 by 2 block determines the other entries."""
    for D in range(1, 7):
        for a, b, c, d in product(range(D + 1), repeat=4):
            M = np.array(
                [[a, b, D - a - b],
                 [c, d, D - c - d],
                 [D - a - c, D - b - d, a + b + c + d - D]],
                dtype=np.int64,
            )
            if M.min() >= 0:
                yield M, D
    yield np.array([[5, 2, 5], [5, 2, 5], [2, 8, 2]], dtype=np.int64), 12


def connected(M):
    """Visit the bipartite support graph independently of the Gram test."""
    rows = {0}
    columns = set()
    while True:
        old = len(rows) + len(columns)
        columns.update(b for a in rows for b in range(3) if M[a, b])
        rows.update(a for b in columns for a in range(3) if M[a, b])
        if old == len(rows) + len(columns):
            return old == 6


def check_kernel(M, D, C, left, right):
    assert 1 <= D <= 12 and M.min() >= 0
    assert np.all(M.sum(axis=0) == D) and np.all(M.sum(axis=1) == D)
    # These integer Gram powers have entries at most D**4.
    P, Q = M @ M.T, M.T @ M
    K1, K2 = P @ P, Q @ Q
    ok = connected(M)
    assert (K1.min() > 0) == ok and (K2.min() > 0) == ok
    if not ok:
        return "disconnected"

    twins = False
    for a in range(3):
        for b in range(a):
            same_row = np.array_equal(M[a], M[b])
            same_column = np.array_equal(M[:, a], M[:, b])
            assert same_row == np.array_equal(K1[a], K1[b])
            assert same_column == np.array_equal(K2[a], K2[b])
            twins |= same_row and same_column

    # The true joint law of the two input words is T/(9*D**2).
    # For each output site the pair law has the same denominator and
    # numerator C.T @ T @ C. Pull that numerator back to the word grid.
    # B=0 iff the word law equals the product of these two pair laws.
    # All tested numerators and products are at most 9*D**4.
    T = np.kron(M, M)
    A = C.transpose(0, 2, 1) @ T @ C
    grid = C @ A @ C.transpose(0, 2, 1)
    assert A.max() <= 3 * D**2 and T.max() <= D**2
    target = 9 * D**2 * T
    # A single mismatched diagonal entry already rules out equality.
    diag = grid.diagonal(axis1=1, axis2=2)
    candidates = np.all(diag[left] * diag[right] == target.diagonal(), axis=1)
    survivors = grid[left[candidates]] * grid[right[candidates]]
    exact = np.all(survivors == target, axis=(1, 2))
    assert bool(exact.any()) == twins, (M, D, exact.sum(), twins)

    singular = int(M[0] @ np.cross(M[1], M[2])) == 0
    assert not twins or singular
    kind = "twins" if twins else ("singular" if singular else "regular")
    return kind, ("positive" if M.min() > 0 else "zeros")


def main():
    C, left, right = balanced_tables()
    counts = Counter(check_kernel(M, D, C, left, right) for M, D in kernels())
    assert counts == {
        "disconnected": 171,
        ("regular", "positive"): 54,
        ("regular", "zeros"): 504,
        ("singular", "positive"): 25,
        ("singular", "zeros"): 78,
        ("twins", "positive"): 5,
        ("twins", "zeros"): 3,
    }
    cases = sum(counts.values()) - counts["disconnected"]
    assert cases == 669
    assert cases * len(left) == 3_371_091
    print("Balanced tables 280. Bijection classes 5040. Nontrivial classes 5039.")
    print("Connected kernel representations 669, including 8 with twins.")
    print("Exact zero-loss criterion verified across 3371091 comparisons.")


if __name__ == "__main__":
    main()
