"""Exact finite proof for Paper VII. Python 3.10+, NumPy and Numba.
No floating point, solver or random seed. Use without -O. All arithmetic
in the two compiled loops is signed 64-bit integer arithmetic.
"""
import itertools as it
from math import comb, factorial
from fractions import Fraction as Q

import numpy as np
from numba import njit

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

D = 700000
P = np.array([0, 0, 0, 0, 9672, 6983, 11749, 19620, 22741, 31222, 38968, 44543, 49934, 55326, 60895, 66644, 72570, 79069, 85164, 92030, 100000, 106134, 113213, 124157, 134571, 136697, 143988, 153286, 162529, 173181, 182160, 198269, 208636, 200421, 211267, 218424, 228272, 240606, 252767, 265226, 277197, 288690, 299777, 313037, 326918, 340876, 357296, 372580, 389093, 406061, 423854, 441465, 462923, 481374, 500329, 516280, 540740, 545987, 559077, 570738, 583961, 603234, 626862, 660157, 700000], dtype=np.int64)
B = 4096
U = D * 64
S = 100000000
C = (S*34911 + 45055)//45056
CUT = 1885
EPS = 1000  # a 0.00001 cushion in the normalized information inequality
LIMIT = np.array([64,64,96,96,120,120,140,140], dtype=np.int64)


def low_mass():
    # Exact knapsack over all ordered eight-tuples with W < CUT.
    dp = {0: (0, 0)}
    for _ in range(8):
        nxt = {}
        for s, (hi, lo) in dp.items():
            for k, a in enumerate(P.tolist()):
                t = s+k*k
                if t >= CUT:
                    break
                prev = nxt.get(t, (-1, 10**12))
                nxt[t] = max(prev[0], hi+a), min(prev[1], lo+k*a)
        dp = nxt
    for w, (hi, lo) in dp.items():
        assert hi < D
        y = Q(B+4*w,5*B)
        assert 1-y*y > Q(34911,45056)*(1-Q(lo,U)) + Q(EPS,S)
    print("Low mass states:", len(dp))


@njit
def ceildiv(x, y):
    return (x+y-1)//y


@njit
def quadratic(W,Z,T,M):
    # f=W/B, z=Z/B.  H = Y(1/5).
    # q(r) = 1-f^2 - C0*(1-m) - b*r + gamma*r^2
    # with b=2*f*z.  Bound S*q(r) from below by a-bu*r+g*r^2.
    h = ceildiv(S*(625*W+125*Z+25*(B-W-Z-T)+T),625*B)
    h2 = ceildiv(h*h,S)
    h4 = ceildiv(h2*h2,S)
    fu = ceildiv(S*W*W,B*B)
    fl = S*W*W//(B*B)
    bu = ceildiv(2*S*W*Z,B*B)
    bl = 2*S*W*Z//(B*B)
    a = S-fu-ceildiv(C*(U-M),U)-EPS
    g = (S-h4)//6-25*(h2-fl)+5*bl+3*S*(U-M)//(40*U)
    if a <= 0 or 25*a-5*bu+g <= 0:
        return False
    if 2*g > 5*bu:
        return 4*a*g > bu*bu
    return True


@njit
def second(row, W):
    # Antipodal pair values. The support inequality guarantees slack >= 0.
    vals = np.empty(128,np.int64)
    vals[0] = row[0]
    for i in range(1,8):
        for j in range(1 << (i-1)):
            vals[j+(1 << (i-1))] = abs(vals[j]-row[i])
            vals[j] += row[i]
    hist = np.zeros(141,np.int64)
    gap = -2*W
    for x in vals:
        hist[x] += 1
        gap += x
    assert gap >= 0
    take = 0
    for k in range(141):
        if k*hist[k] > gap:
            take += gap//k
            break
        take += hist[k]
        gap -= k*hist[k]
    j = take//2
    z = min(64*j,16*j*j,B-W)
    if row[0] == 20 and row[5] == 20 and row[6] == 10 and row[7] == 10:
        z = min(z,520)
    return z

@njit
def enumerate_rows(i, total, W, R, M, row, signs, stats, first):
    upper = min(row[i-1] if i else 64, LIMIT[i]-total)
    for k in range(upper, -1, -1):
        if W+(8-i)*k*k < CUT:
            break
        w = W+k*k
        if w > B:
            continue
        # Prefix support, using the average of |x+k| and |x-k|.
        score = 0
        for j in range(1 << i):
            score += max(signs[i,j],k)
        if 64*score < w*(1 << i):
            continue
        row[i] = k
        r = R+P[k]
        m = M+k*P[k]
        if i < 7:
            for j in range(1 << i):
                signs[i+1,j] = signs[i,j]+k
                signs[i+1,j+(1 << i)] = abs(signs[i,j]-k)
            enumerate_rows(i+1,total+k,w,r,m,row,signs,stats,first)
            continue
        stats[0] += 1
        near = True
        prefix = 0
        for q in range(7):
            prefix += row[q]
            if q == 2 or q == 4 or q == 6:
                v = 32 if q==2 else (24 if q==4 else 20)
                if max(row[0]-v,v-row[q],row[q+1]) > (q+1)*v-prefix:
                    near = False
                    break
        if not near:
            continue
        stats[1] += 1
        if row[0]==64 or (row[0]==20 and row[6]==20 and row[7]==0):
            assert r == D
            assert m == (U if row[0]==64 else 20*D)
            stats[2] += 1
            continue
        # If the known mass at degrees >=5 exceeds all available mass,
        # this profile cannot occur for a balanced output.
        h = 140-prefix
        t = max(0,20-h)**2 + 21*max(0,4-h)**2
        if w+t > B:
            stats[3] += 1
            continue
        if r >= D:
            if stats[6] == 0:
                first[:] = row
            stats[6] += 1
            continue
        # A cheap uniform check on the entire interval, ignoring W_2.
        y = ceildiv(S*(B+4*w),5*B)
        if S-ceildiv(y*y,S)-ceildiv(C*(U-m),U) > EPS:
            stats[4] += 1
            continue
        z = min(B-w-t,second(row,w))
        if not quadratic(w,z,t,m):
            if stats[6] == 0:
                first[:] = row
            stats[6] += 1
        else:
            stats[5] += 1


def profiles():
    assert len(P)==65 and P[0]==0 and min(P)>=0 and max(P)<=D
    assert list(LIMIT)==[64*sum(comb(q,j)*abs(q-2*j) for j in range(q+1))//(1<<q)
                         for q in range(1,9)]
    low_mass()
    stats = np.zeros(7,np.int64)
    first = np.zeros(8,np.int64)
    enumerate_rows(0,0,0,0,0,np.zeros(8,np.int64),np.zeros((8,128),np.int64),stats,first)
    print("Filtered counts:",stats.tolist())
    assert stats[0] == 40825552 and stats[2] == 2
    assert stats[6] == 0, first
    assert sum(stats[2:]) == stats[1]

def majority(signs):
    return 1 if sum(signs)>0 else -1


def cases():
    # Fourier coefficients of small majorities.
    for n, target in [(3,32),(5,24),(7,20)]:
        words = list(it.product((-1,1),repeat=n))
        c = [sum(majority(x)*x[i] for x in words)*64//len(words) for i in range(n)]
        assert c == [target]*n
    import math
    for degree, target in [(5,4),(7,20)]:
        for I in it.combinations(range(7),degree):
            assert abs(sum(majority(x)*math.prod(x[i] for i in I) for x in words)) == 2*target

    # Restriction of the degree-two kernel to the zero scores of (20^6,10^2).
    zeros = [x+(1,) for x in words if 2*sum(x[:6])+x[-1]+1 == 0]
    assert len(zeros) == 20
    def kernel(x,y):
        return (sum(a*b for a,b in zip(x,y))**2-8)//2
    assert max(sum(abs(kernel(x,y)) for y in zeros) for x in zeros)==104

    # Two possible overlap sizes for signed majorities.
    for overlap in [6,7]:
        n = 14-overlap
        dots=[]
        for d in range(overlap+1):
            dot=0
            for x in it.product((-1,1),repeat=n):
                y=tuple(-t for t in x[:d])+x[d:overlap]+x[7:]
                dot+=majority(x[:7])*majority(y)
            dots.append(dot)
        assert [i for i,z in enumerate(dots) if not z] == ([3] if overlap==6 else [3,4])
        print("Overlap",overlap,"unnormalized inner products:",dots)

    # Seven-bit shapes after normalizing the first row.
    triples=[frozenset(t) for t in it.combinations(range(7),3)]
    seven=[frozenset(c) for c in it.combinations(triples,6)
           if all(len(a&b)==1 for a,b in it.combinations(c,2))]
    orbit={frozenset(frozenset(p[i] for i in t) for t in seven[0])
           for p in it.permutations(range(7))}
    assert set(seven)==orbit and len(orbit)==210

    # Normalized conference cores. Row i is encoded by its three wins.
    choices=[[t for t in triples if i not in t] for i in range(7)]
    def extend(rows):
        i=len(rows)
        if i==7:
            yield tuple(rows)
            return
        for t in choices[i]:
            if all(((j in t)!=(i in u)) and len(t&u)==1 for j,u in enumerate(rows)):
                yield from extend(rows+[t])
    cores=set(extend([]))
    first=next(iter(cores))
    orbit=set()
    for p in it.permutations(range(7)):
        mapped=[None]*7
        for i,t in enumerate(first):
            mapped[p[i]]=frozenset(p[j] for j in t)
        orbit.add(tuple(mapped))
    assert orbit==cores and len(cores)==240

    # Realize one example from each class.
    A=[[(-1)**((i&j).bit_count()) for j in range(1,8)] for i in range(1,8)]
    H=[[0]+[1]*7]+[[1]+[0 if j==i else (1 if j in t else -1) for j in range(7)]
                    for i,t in enumerate(first)]
    for mat in (A,H):
        images=set()
        for word in it.product((-1,1),repeat=len(mat)):
            images.add(tuple(majority(a*b for a,b in zip(word,row)) for row in mat))
        assert len(images)==2**len(mat)
    labeled7=210*factorial(6)*2**13
    padded=8*8*2*labeled7
    dense=factorial(8)*2**14*len(cores)
    assert padded==dense==158544691200
    print("Eight-bit minimizers:",padded,dense,"total",padded+dense)


if __name__=="__main__":
    cases()
    profiles()
    print("All exact checks passed.")
