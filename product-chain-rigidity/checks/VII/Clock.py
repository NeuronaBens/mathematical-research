"""Paper VII, odd one-cycle construction. Bit 1 codes the sign -1.
python Clock.py --test
python Clock.py --bits 8192 --word 0x0
Only the 23-bit seed table is materialized. The optional clock override
in the Python API allows exhaustive tests on small cubes.
"""
import argparse
from pathlib import Path
import hashlib
import numpy as np


def seed_table():
    raw = Path(__file__).with_name("orbits.txt").read_bytes()
    if hashlib.sha256(raw).hexdigest() != "569afc549cb3565d772150bc62e9aa9b8cd08a6860cad0b9147b4844c43679ec":
        raise ValueError("Check orbits.txt against the Paper VI distribution")
    pairs = np.array([[int(v, 16) for v in ln.split()] for ln in raw.splitlines()],
                     dtype=np.int32)
    j = np.arange(23, dtype=np.int32)
    digits = (pairs[:, :, None] >> j) & 1
    full = (1 << 23) - 1
    F = np.full(full+1, -1, dtype=np.int32)
    for a in sorted({pow(2, i, 23) for i in range(11)}):
        for b in range(23):
            x, y = (digits @ (1 << ((j*a + b) % 23))).T
            F[x], F[full-x] = y, full-y
    fixed = np.flatnonzero(F < 0)
    if len(fixed) != 140:
        raise ValueError("Orbit count")
    F[fixed] = fixed
    return F


class Lift:
    def __init__(self, N, n, table, s=None):
        self.N, self.n = N, n
        self.s = 2*(N-1).bit_length() if s is None else s
        self.d = N-self.s-1
        self.F = np.asarray(table, dtype=np.int32)
        if self.d < n or self.s < 1 or self.F.shape != (1 << n,):
            raise ValueError("Need a full seed table and room for clock and seed")
        if np.any(np.bincount(self.F, minlength=1 << n) != 1):
            raise ValueError("Seed must be a permutation")
        self.blocks = self.d//n
        self.reset = None

    def _last_table(self):
        if self.reset is None:
            # Product of inverse powers 1, 2, ..., 2^(s-1) gives F^(1-M).
            idx = np.arange(self.F.size, dtype=np.int32)
            power = np.empty_like(idx)
            power[self.F] = idx
            for k in range(self.s):
                idx = power[idx]
                if k+1 < self.s:
                    power = power[power]
            self.reset = idx
        return self.reset

    def __call__(self, word):
        if word < 0 or word.bit_length() > self.N:
            raise ValueError("Input does not fit the cube")
        # Complement all physical bits when the orientation bit is set.
        full = (1 << self.N)-1
        e = word >> (self.N-1)
        raw = word ^ (e*full)
        u = raw >> self.d
        x = raw & ((1 << self.d)-1)
        last = u == (1 << self.s)-1
        tab = self._last_table() if last else self.F
        # Keep the incomplete block, if present, unchanged before carry.
        size = self.blocks*self.n
        y = (x >> size) << size
        for p in range(0, size, self.n):
            y |= int(tab[(x >> p) & ((1 << self.n)-1)]) << p
        if last:
            y = (y+1) % (1 << self.d)
            e ^= int(y == 0)
        else:
            y |= (u+1) << self.d
        return y ^ (full*e)


def test():
    if not __debug__:
        raise RuntimeError("Use without -O")
    # Test with odd and non-odd seeds, including leftover bits.
    for n, table in [(2, [1,3,0,2]), (3, [2,5,7,0,3,1,4,6])]:
        for N, s in [(7,2), (9,1), (12,4), (15,3)]:
            lift = Lift(N,n,table,s)
            full = (1 << N)-1
            seen = bytearray(full+1)
            word = 0
            for _ in range(full+1):
                assert not seen[word]
                seen[word] = 1
                nxt = lift(word)
                assert nxt == (lift(word ^ full) ^ full)
                word = nxt
            assert word == 0 and all(seen)
            print(f"n={n}, N={N}, s={s} : one odd cycle of length {full+1}")
    F = seed_table()
    assert np.all(F + F[::-1] == (1 << 23)-1)
    lift = Lift(8192,23,F)
    full = (1 << lift.N)-1
    last = ((1 << lift.s)-1) << lift.d
    assert lift(0) == 1 << lift.d
    assert lift(last) == 1
    assert lift(last | ((1 << lift.d)-1)) == full
    # Independently run the forward clock power on every reset value
    # used by one nontrivial word, with the carry undone.
    x = int("123456789abcdef"*137,16) & ((1 << lift.d)-1)
    y = (lift(last | x)-1) % (1 << lift.d)
    mask = (1 << 23)-1
    idx = np.array([(y >> (23*i)) & mask for i in range(lift.blocks)], np.int32)
    power = F
    for i in range(lift.s):
        idx = power[idx]
        if i+1 < lift.s:
            power = power[power]
    assert all(int(v) == ((x >> (23*i)) & mask) for i,v in enumerate(idx))
    assert x >> (23*lift.blocks) == y >> (23*lift.blocks)
    assert lift((last | x) ^ full) == lift(last | x) ^ full
    print("8192-bit instance: seed parity, regular tick, reset, carry, orientation and inverse power verified.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--test", action="store_true")
    p.add_argument("--bits", type=int, default=8192)
    p.add_argument("--word", type=lambda x: int(x,0), default=0)
    arg = p.parse_args()
    if arg.test:
        test()
    else:
        print(hex(Lift(arg.bits, 23, seed_table())(arg.word)))
