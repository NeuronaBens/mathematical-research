"""Exact zero-deficit checks for Article A on two ternary sites.

Run with python -B check_pairs.py. Only integer arithmetic and the Python
standard library are used. These finite tests do not prove stability.
"""

from itertools import permutations
from math import factorial


def representatives():
    """One output coding per orbit of coordinate and label permutations."""
    # Each coordinate uses every symbol. Relabel in order of first occurrence,
    # then put the two distinct coordinate sequences in lexicographic order.
    # The first word maps to (0, 0), and we permute the other eight images.
    for tail in permutations(range(1, 9)):
        images = (0,) + tail
        first = tuple(i // 3 for i in images)
        second = tuple(i % 3 for i in images)
        if (first < second and first.index(1) < first.index(2)
                and second.index(1) < second.index(2)):
            yield images


def gram(rows):
    """Integer numerator of the matrix times its transpose."""
    return tuple(tuple(sum(a * b for a, b in zip(r, s)) for s in rows)
                 for r in rows)


def count_zero(matrix, codings):
    """Count codings making the two recoded time pairs independent."""
    scale = sum(matrix[0])
    if (len(matrix) != 3 or any(len(row) != 3 for row in matrix)
            or scale <= 0 or min(map(min, matrix)) < 0
            or any(sum(row) != scale for row in matrix)
            or any(sum(col) != scale for col in zip(*matrix))):
        raise ValueError("Expected a scaled doubly stochastic ternary matrix")
    denominator = 9 * scale**2
    weights = [matrix[i // 3][j // 3] * matrix[i % 3][j % 3]
               for i in range(9) for j in range(9)]
    count = 0
    for images in codings:
        first, second = [0] * 9, [0] * 9
        pairs = [(3 * (i // 3) + j // 3, 3 * (i % 3) + j % 3)
                 for i in images for j in images]
        for (a, b), weight in zip(pairs, weights):
            first[a] += weight
            second[b] += weight
        # The joint and each marginal have the same denominator. Since the
        # recoding is bijective, each ordered pair of images occurs once.
        if all(first[a] * second[b] == weight * denominator
               for (a, b), weight in zip(pairs, weights)):
            count += 1
    return count


def main():
    codings = list(representatives())
    orbit_size = 2 * factorial(3)**2
    if len(codings) * orbit_size != factorial(9) or tuple(range(9)) not in codings:
        raise ArithmeticError("Invalid orbit enumeration")

    directed = ((5, 2, 5), (5, 2, 5), (2, 8, 2))
    cases = [
        ("directed rank two", directed, 1),
        ("forward then backward", gram(directed), 24),
        ("backward then forward", gram(tuple(zip(*directed))), 24),
        ("indistinguishable pair", ((5, 5, 2), (5, 5, 2), (2, 2, 8)), 24),
        ("three-state bound", ((14, 4, 2), (4, 11, 5), (2, 5, 13)), 1),
        ("connected support", ((0, 1, 1), (1, 0, 1), (1, 1, 0)), 1),
    ]
    print("A |", len(codings), "orbits of", orbit_size, "bijections")
    for name, matrix, expected in cases:
        observed = count_zero(matrix, codings)
        if observed != expected:
            raise ArithmeticError((name, expected, observed))
        print("A |", name, "| zero-loss orbits", observed)


if __name__ == "__main__":
    main()
