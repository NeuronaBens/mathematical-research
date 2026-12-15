"""Independent full-table verification. Requires Python 3.10+ and NumPy."""
from pathlib import Path
from fractions import Fraction
import numpy as np

if not __debug__:
    raise RuntimeError("The checks require assertions.")
n = 23
N = 2**n
path = Path(__file__).resolve().parent / "orbits.txt"
pairs = np.array([[int(x, 16) for x in row.split()] for row in
                  path.read_text("ascii").splitlines()], dtype=np.int32)
assert pairs.shape == (16578, 2)
assert (pairs >= 0).all() and (pairs < N).all()
coordinates = np.arange(n, dtype=np.int32)
digits = (pairs[:, :, None] >> coordinates) & 1
table = np.full(N, -1, dtype=np.int32)
# Construct every affine permutation of the positions explicitly.
for factor in sorted({i*i % n for i in range(1, n)}):
    for offset in range(n):
        powers = 1 << ((coordinates*factor + offset) % n)
        x, y = (digits @ powers).T
        assert (table[x] == -1).all()
        table[x] = y
        table[(N-1)-x] = (N-1)-y
fixed = np.flatnonzero(table < 0)
assert len(fixed) == 140
table[fixed] = fixed
assert np.all(np.bincount(table, minlength=N) == 1)
assert np.all(table + table[::-1] == N-1)
print("Full permutation of", N, "words verified.")


def columns(labels):
    return [int.from_bytes(np.packbits((labels >> i) & 1).tobytes(), "little")
            for i in range(n)]


X = columns(np.arange(N, dtype=np.int32))
Y = columns(table)
raw = [[N - 2 * (x ^ y).bit_count() for x in X] for y in Y]
first = raw[0]
print("First row:", first)
assert all(row == first[-i:] + first[:-i] for i, row in enumerate(raw))
m = max(map(abs, first))
shift = next(i for i, z in enumerate(first) if abs(z) == m)
assert sum(abs(row[(i+shift) % n]) for i, row in enumerate(raw)) == n*m
weights = [sum(u*u for u in row) for row in raw]
q = Fraction(n*N**4 - sum(w*w for w in weights), n*(N-m)*N**3)
assert q < Fraction(752, 1000)
assert min(weights)*1000 >= 609*N**2 and m*1000 <= 167*N
print("Maximizing cyclic shift:", shift)
print("High-noise coefficient:", q)
print("All 529 correlation sums computed directly.")
