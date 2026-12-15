"""Table-free 15-bit counterexample. Python 3.10+, standard library only."""
from fractions import Fraction
from collections import Counter

if not __debug__:
    raise RuntimeError("Run without -O")
n = 15
size = 1 << n
mask = size - 1
indices = range(n)


def assignment(c):
    """Deterministic square Hungarian algorithm, smallest column wins ties."""
    m = len(c)
    u, v, p, back = [[0]*(m+1) for _ in range(4)]
    for row in range(1, m+1):
        p[0] = row
        j = 0
        dist = [10**9]*(m+1)
        used = [False]*(m+1)
        while True:
            used[j] = True
            i = p[j]
            next_j = 0
            for h in range(1, m+1):
                if used[h]:
                    continue
                reduced = c[i-1][h-1]-u[i]-v[h]
                if reduced < dist[h]:
                    dist[h], back[h] = reduced, j
                if dist[h] < dist[next_j]:
                    next_j = h
            delta = dist[next_j]
            for h in range(m+1):
                if used[h]:
                    u[p[h]] += delta
                    v[h] -= delta
                else:
                    dist[h] -= delta
            j = next_j
            if not p[j]:
                break
        while j:
            p[j] = p[back[j]]
            j = back[j]
    result = [None]*m
    for j in range(1, m+1):
        result[p[j]-1] = j-1
    assert sorted(result) == list(range(m))
    return result


def bit(x, i):
    return 2*((x >> i) & 1)-1


def sign(i, j):
    return (-1)**(((i+1) & (j+1)).bit_count())


masks = [sum((sign(i, j) < 0) << i for i in indices) for j in indices]


def majority(x):
    return sum(((x ^ m).bit_count() >= 8) << j for j, m in enumerate(masks))


initial = list(map(majority, range(size)))
freq = Counter(initial)
centers = [x for x in range(size//2) if freq[x] == 16]
assert len(centers) == 448
all_centers = centers + [x ^ mask for x in centers]
assert set(initial[x] for x in all_centers) == set(all_centers)
assert all(initial[initial[x]] == x for x in all_centers)
neighbors = [x ^ (1 << i) for x in all_centers for i in indices]
assert len(set(neighbors)) == 13440
assert set(neighbors) == set(range(size)) - set(initial)
assert all(initial[x ^ (1 << i)] == initial[x] for x in all_centers for i in indices)

assert all(sum(bit(x, i)*bit(initial[x], j) for x in all_centers)
           == 224*sign(i, j) for i in indices for j in indices)

counts = [[0]*n for i in indices]
perms = [None]*len(centers)
for step in range(2):
    for k, x in enumerate(centers):
        y = initial[x]
        if step:
            for i, j in enumerate(perms[k]):
                counts[i][j] -= 1
        cost = [[(1000000 if bit(x,i)*bit(y,j) != sign(i,j) else 0) +
                 counts[i][j] * 1000 + ((i+j+k+step) % 15)
                 for j in indices] for i in indices]
        p = assignment(cost)
        for i, j in enumerate(p):
            assert bit(x, i)*bit(y, j) == sign(i, j)
            counts[i][j] += 1
        perms[k] = p
    if all(29 <= v <= 30 for row in counts for v in row):
        break
print("Sweeps:", step+1, "counts:", sorted(Counter(v for row in counts for v in row).items()))
assert step == 1
assert all(29 <= v <= 30 for row in counts for v in row)

# The construction only changes the leaves of the stars.
F = initial.copy()
for x, p in zip(centers, perms):
    y = initial[x]
    for i, j in enumerate(p):
        a, b = x ^ (1 << i), y ^ (1 << j)
        F[a] = b
        F[a ^ mask] = b ^ mask
assert sorted(F) == list(range(size))
assert all(F[x ^ mask] == (F[x] ^ mask) for x in range(size))
print("Permutation of 32768 words verified.")

# Compute every signed correlation directly, with no use of the formula.
def count(i, j):
    return size-2*sum(((x >> i) ^ (y >> j)) & 1 for x, y in enumerate(F))


raw = [[count(i, j) for j in indices] for i in indices]
assert all(raw[i][j] == sign(i,j)*(6416 + 8*counts[i][j])
           for i in indices for j in indices)
assert all(sorted(map(abs, row)) == [6648]*2+[6656]*13 for row in raw)
assert all(sorted(map(abs, col)) == [6648]*2+[6656]*13 for col in zip(*raw))
hit = assignment([[-abs(v) for v in row] for row in raw])
assert all(abs(raw[i][j]) == 6656 for i, j in enumerate(hit))
w = Fraction(13*6656**2 + 2*6648**2, size**2)
m = Fraction(6656, size)
q = (1-w*w)/(1-m)
assert q == Fraction(14477489239125,18691697672192) < Fraction(34911,45056)
print("Assignment:", hit)
print("15-bit coefficient:", q)

# Independent check of the seven-bit benchmark.
H = [sum(((x^a).bit_count() >= 4) << i
         for i, a in enumerate([85,102,51,120,45,30,75])) for x in range(128)]
assert all(H[H[x]] == x for x in range(128))
for i in range(7):
    row = [bit(y, i) for y in H]
    masses = [0]*8
    for k in range(128):
        numerator = sum(v*(-1)**((k & x).bit_count()) for x, v in enumerate(row))
        if k.bit_count() == 1:
            assert abs(numerator) == 40
        masses[k.bit_count()] += numerator**2
    assert masses == [64*z for z in (0,175,0,35,0,21,0,25)]
print("Seven-bit benchmark verified.")
