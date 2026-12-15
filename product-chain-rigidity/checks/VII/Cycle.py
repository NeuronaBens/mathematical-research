"""Explicit odd single cycles for Paper VII. Low n bits hold the seed.
python Cycle.py --test
python Cycle.py --bits 23 --word 0x1a
python Cycle.py --bits 42 --seed 15 --word 0x1a
"""
import argparse
import contextlib
import io
from fractions import Fraction as Q
from Clock import seed_table
import numpy as np


def core(n):
    if n == 15:
        with contextlib.redirect_stdout(io.StringIO()):
            from Small15 import F
        full = np.array(F, np.int32)
        order = [9,10,13,8,12,11,14,3,2,1,5,0,7,6,4]
        return sum(((full >> i) & 1) << j for j,i in enumerate(order)) ^ 5281
    if n != 23:
        raise ValueError("Choose seed 15 or 23")
    t = seed_table() ^ 3386161
    a = np.array([0,1,8,23,106,5183],np.int32)
    b = np.roll(t[a],-1)
    b[0] ^= (1 << n)-1
    t[a] = b
    t[((1 << n)-1)-a] = ((1 << n)-1)-b
    return t


def step(word,N,n,tab):
    """On the two long orbits, count up and then down."""
    if N < n or word < 0 or word.bit_length() > N:
        raise ValueError("Check the dimension and input word")
    mask = (1 << n)-1
    x, y = word & mask, word >> n
    top = (1 << (N-n))-1
    z = int(tab[x])
    if x == 0:
        if y == top:
            z ^= mask
        else:
            y += 1
    if x == mask:
        if y == 0:
            z ^= mask
        else:
            y -= 1
    return (y << n) | z


def checks(n):
    t = core(n)
    m = (1 << n)-1
    assert np.all(t+t[::-1]==m)
    # A cycle and its complementary image cover the seed cube disjointly.
    seen = bytearray(m+1)
    x = 0
    for _ in range(1 << (n-1)):
        assert not seen[x] and not seen[x ^ m]
        seen[x] = seen[x ^ m] = 1
        x = int(t[x])
    assert x == 0 and all(seen)
    print(n, "bits: two complementary cycles of length", 1 << (n-1))
    for k in [0,1,2,8,32,201]:
        N = n+k
        full = (1 << N)-1
        for x in [0,1,2,m-1,m]:
            for y in [0,1 << (k-1) if k else 0,(1 << k)-1]:
                v = x | (y << n)
                assert step(full-v,N,n,t) == full-step(v,N,n,t)
    for k in ([0,1,3,5] if n==15 else [0,1]):
        N = n+k
        x = 0
        for i in range(1 << N):
            if i == (1 << (N-1)):
                assert x == (1 << N)-1
            x = step(x,N,n,t)
            assert x or i == (1 << N)-1
        assert x == 0
        print(f"n={n}, N={N}: full period {1<<N}")


def bounds():
    w = Q(13*6656**2+2*6648**2,32768**2)
    for e,cost in [(Q(1,8192),0),(Q(1,16384),Q(25,24)*8/8192)]:
        a = 15*(1-(w-Q(41,100)*e)**2+Q(25,1440000))+cost
        b = 15*(1-Q(13,64)-e)
        assert a < Q(77477,100000)*b
    d = Q(12,2**23)
    l = Q(609,1000)-20*d
    b = 1-Q(16333,100000)-2*d
    assert Q(342521,2097152) < Q(16333,100000)
    a = 1-l*l+Q(25,24)*8*Q(4,2**23)/23
    assert a < Q(752,1000)*b
    assert a + (Q(25,144)-l**4/6)/25 < Q(760,1000)*b
    print("Uniform rational bounds verified for both lifts.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--test", action="store_true")
    p.add_argument("--bits", type=int, default=23)
    p.add_argument("--seed", type=int, choices=[15,23])
    p.add_argument("--word", type=lambda x: int(x,0), default=0)
    args = p.parse_args()
    if args.test:
        if not __debug__:
            raise RuntimeError("Run without -O")
        bounds()
        checks(15)
        checks(23)
    else:
        n = args.seed or (23 if args.bits>=23 else 15)
        print(hex(step(args.word,args.bits,n,core(n))))
