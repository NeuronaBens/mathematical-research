"""Finite stress tests for the selector in Article C, Proposition 5.1.

Use integers for raw correlations and fractions for all inequalities.
The stronger coefficient used here is only a test on finite inputs.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product

if not __debug__:
    raise RuntimeError("Run without -O.")

points = list(product((-1, 1), repeat=2))
words = [x+s for s in points for x in points]
perms = list(permutations(points))
assignments = list(permutations(range(4)))
benchmark = 1-Q(7978, 10**4)**4 + Q(1, 10**41)


def corr(inputs, outputs):
    return [[sum(x*y for x, y in zip(X, Y)) for X in zip(*inputs)]
            for Y in zip(*outputs)]


rows = [corr(points, branch) for branch in perms]
seen = 0
for choices in combinations_with_replacement(range(24), 4):
    # The same two selector bits are added to both words.
    outputs = [y+s for idx, s in zip(choices, points) for y in perms[idx]]
    assert len(set(outputs)) == 16
    block = corr(words, outputs)
    a, b, c, d = [sum(rows[k][i][j] for k in choices)
                  for i in range(2) for j in range(2)]
    assert block == [[a,b,0,0], [c,d,0,0], [0,0,16,0], [0,0,0,16]]
    match = max(abs(a)+abs(d), abs(b)+abs(c))
    assert max(sum(abs(block[i][j]) for i, j in enumerate(perm))
               for perm in assignments) == 32 + match
    cubic = Q(sum(abs(v)**3 for v in (a,b,c,d)), 16**3)
    assert Q(match, 16) >= cubic
    loss = 2 - Q((a*a+b*b)**2 + (c*c+d*d)**2, 16**4)
    assert loss >= benchmark*(2-cubic)
    seen += 1

assert seen == 17550
print("C: selector, assignment and two-bit tests passed for", seen, "multisets.")
