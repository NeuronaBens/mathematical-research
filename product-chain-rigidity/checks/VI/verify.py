"""Exact verification of the Paper VI witness, using the standard library.
Run python verify.py from any directory. Python 3.10 or later.
"""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha256

B = 23
N = 1 << B
MASK = N - 1
BASE = Path(__file__).resolve().parent
R = {pow(2, i, B) for i in range(11)}
assert R == {i*i % B for i in range(1, B)}
if not __debug__:
    raise RuntimeError("Run without optimization so that assertions are enabled.")


def twice(x):
    return sum(((x >> j) & 1) << (2*j % B) for j in range(B))


def orbit(x, covered):
    # The two nested loops and complements generate the full group.
    for _ in range(11):
        y = x
        for _ in range(B):
            assert not covered[y] and not covered[y ^ MASK], ("overlap", x, y)
            covered[y] = covered[y ^ MASK] = 1
            y = (y >> 1) | ((y & 1) << 22)
        x = twice(x)


def totals(x, y):
    # Dot products of sign words for each class of differences j-i.
    diag = B - 2 * (x ^ y).bit_count()
    total = (2*x.bit_count() - B) * (2*y.bit_count() - B)
    res = sum(B - 2 * (y ^ ((x >> k) | ((x << (B-k)) & MASK))).bit_count()
              for k in R)
    return diag, res, total - diag - res


def main():
    data = (BASE / "orbits.txt").read_bytes()
    assert sha256(data).hexdigest() == "569afc549cb3565d772150bc62e9aa9b8cd08a6860cad0b9147b4844c43679ec"
    rows = [tuple(int(t, 16) for t in line.split()) for line in data.splitlines()]
    assert len(rows) == 16578
    left, right = bytearray(N), bytearray(N)
    sums = [0, 0, 0]
    for x, y in rows:
        assert 0 <= x < N and 0 <= y < N
        orbit(x, left)
        orbit(y, right)
        for j, val in enumerate(totals(x, y)):
            sums[j] += 506 * val
    assert left == right and left.count(0) == 140
    for x, filled in enumerate(left):
        if not filled:
            for j, val in enumerate(totals(x, x)):
                sums[j] += val
    print("Bijection verified:", len(rows), "free orbits and 140 fixed words.")
    size = (23, 253, 253)
    assert all(s % c == 0 for s, c in zip(sums, size))
    raw = tuple(s // c for s, c in zip(sums, size))
    print("Correlation numerators (diagonal, residues, nonresidues):", raw)
    assert raw == (-1370020, 1359468, -1370084)
    d, u, v = (Q(i, N) for i in raw)
    m = max(abs(d), abs(u), abs(v))
    w = d*d + 11*(u*u + v*v)
    assert w >= Q(609, 1000) and m <= Q(167, 1000)
    rho = (1-w*w)/(1-m)
    old = Q(34911, 45056)
    assert rho < Q(752, 1000) < old
    print("Maximum matching per site:", m)
    print("First-level mass per row:", w)
    print("High-noise coefficient:", rho)
    print("Seven-bit gap:", old - rho)
    print("All exact checks passed.")


if __name__ == "__main__":
    main()
