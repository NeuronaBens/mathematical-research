"""Reproducible arithmetic and counterexample tests. Standard library, Python 3.10+."""
from fractions import Fraction as Q
from math import factorial, sqrt, log, isqrt
from itertools import combinations, permutations, product
from collections import Counter
import subprocess
import sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O")
HERE = Path(__file__).resolve().parent
subprocess.run([sys.executable, "-B", "-u", str(HERE/"CheckRow.py")], check=True)

# Ternary estimates from the three written arguments.
from fractions import Fraction as F
l, u = F(264575,100000), F(264576,100000)
assert l*l < 7 < u*u
lo, hi = (9+l)/20, (9+u)/20
assert F(58,100) < lo < hi < F(583,1000)
assert (9-l)/20 < lo**2
assert 3 < 52*(hi*(1-hi))**2
assert F(1,16) < lo**5 < hi**5 < F(7,100)
small, large = (28-8*u)/3, (28-8*l)/3
assert (2*l-4)**2 > F(73,100)*large
assert (2*(3-l)*(u-1))**2 < F(34,100)**2*small**3
assert 9*(24-1)**2 > 192*24 and 1+F(48*50,49) <= 50
assert F(708,1000)**2 > F(1,2) > F(7,10)**2
assert F(278,1000)**2 > F(2,26)
assert 3*F(708,1000)/26+F(278,1000) < F(36,100)
# The proof of Article A uses only the following path to 1/16000.
a0, h, r = Q(124,125), Q(73,100), Q(7,100)
assert 1-50*(1-a0) == Q(3,5)
assert 6 / (Q(3,5)*h*a0) <= 14
assert 2 < (Q(5,3)*(1-2*r))**2
assert Q(5,3)*6*14 == 140
assert 1/(1-a0) == 125 and 1/(2*(1+2*r))-2*r*r >= Q(21,50)
cost_short = Q(2,3)*(1280+140*52)/Q(21,50)+28*52
assert cost_short == Q(947728,63) < 16000
print("A: five-step bound D/B <=",cost_short)

# The characteristic-function and variance estimates in Article C.
# pi < 22/7 also follows from the bracket in CheckRow.py.
piUpper = Q(22,7)
assert piUpper / Q('.79') < 4
assert Q('.55')*piUpper**2/(2*Q('.79')**2) < Q('4.4')
# log(1-x) >= -x/(1-x) for 0 <= x < 1, x = u^2/2 <= 1/200.
assert Q(1,2)/(1-Q(1,200)) < Q('.55')
y = Q('4.4')
exp_bound = sum(y**k/factorial(k) for k in range(17))
exp_bound += y**17/factorial(17)/(1-y/18)
assert exp_bound < 100
eta, delta = Q(1,10**10), Q(1,10**40)
error = 4*(eta+2*delta) + 3*delta/eta
L1, L2 = 8/eta**2, 15/eta**3
variance = 3*(2*error + 2*L1**2*delta**2+4*(L1**2+L2**2)*delta**2)
assert variance < Q(1,10**8) < Q(1,1600000)
assert Q(1,10**6)*delta**3/21 > Q(1,10**128)
print("Characteristic obstruction and final rounding verified exactly.")

# Article C. The historical calculation above used a cutoff on the
# maximum normalized coefficient. The sharper proof cuts on cubic mass.
tau, delta, eta = Q('1e-11'), Q('1e-34'), Q('1e-6')
z0 = Q(79,100)
assert Q('0.7978')-delta > z0
assert delta/z0**3 < tau**3
assert 1+1/(2*z0**3) < 3
assert z0**2 > 1-z0
assert (1-Q('0.798')**4)/7000 > Q(1,10**5)
assert piUpper/(2*z0*Q(3,4)) < Q(8,3) and tau*Q(8,3) < Q(1,10)
y = Q('2.91')
assert Q('.55')*piUpper**2/(4*z0**2*Q(3,4)) < y
assert sum(y**k/factorial(k) for k in range(17)) + y**17/factorial(17)/(1-y/18) < 20
assert (Q(1,20)/Q(8,3))**2 > Q(1,3000)
error = 4*(eta+2*tau) + 6*delta/eta
L1, L2 = 8/eta**2, 15/eta**3
variance = 3*(2*error + (2*L1**2+4*(L1**2+L2**2))*tau*delta/z0**3)
assert variance < Q(3,10**5)
assert Q(19,4)/(1-Q(3,4)-6000*Q(3,10**5)) < 68
assert Q(1,10**5)*delta/69 > Q(1,10**41)
print("C: variance bound",variance,"and strict gain 1e-41 verified.")

# Exhaustive 4-input stress test (includes constants and unbalanced functions).
# Since 2/pi > 2/(22/7), a sharper upper bound for c0 is used here.
# The left side is exact. A smaller z in the last term is conservative.
def binary():
    old = Q(2,5)
    c0_high = 1 - (2/piUpper)**2
    xs = list(product((-1,1),repeat=4))
    seen = set()
    for f in product((-1,1),repeat=16):
        raw = tuple(sorted(abs(sum(y*x[j] for x,y in zip(xs,f))) for j in range(4)))
        if raw in seen:
            continue
        seen.add(raw)
        s = Q(sum(t*t for t in raw),256)
        zlow = Q(isqrt(s.numerator*(10**16)//s.denominator),10**8)
        p = Q(sum(t**3 for t in raw),4096)
        assert 1-s*s >= old*(1-p)
        assert 1-s*s >= c0_high*(1-p+p*(1-zlow)/1000)
    print("All 65536 Boolean 4-input functions checked,",len(seen),"distinct sorted profiles.")
binary()

# Numerical adversarial diagnostic only. Check all balanced ternary rows at n=2.
def ternary():
    letters = range(3)
    words = list(product(letters,repeat=2))
    u = [x/sqrt((28-8*sqrt(7))/3) for x in [2,sqrt(7)-3,1-sqrt(7)]]
    rho = (9+sqrt(7))/20
    r = rho**5
    K = [[.7,.2,.1],[.2,.55,.25],[.1,.25,.65]]
    M = K
    for step in range(4):
        M = [[sum(M[i][k]*K[k][j] for k in letters) for j in letters] for i in letters]
    def info(T):
        return sum(x*log(3*x) for row in T for x in row)/3
    T = [[M[x[0]][y[0]]*M[x[1]][y[1]] for y in words] for x in words]
    v = [[sqrt(1.5),-sqrt(1.5),0],[1/sqrt(2),1/sqrt(2),-sqrt(2)]]
    counts = Counter()
    for a0 in combinations(range(9),3):
        for a1 in combinations([i for i in range(9) if i not in a0],3):
            G = [0 if i in a0 else 1 if i in a1 else 2 for i in range(9)]
            probs = [[0.]*3 for _ in letters]
            for i,j in product(range(9),repeat=2):
                probs[G[i]][G[j]] += T[i][j]/3
            g = (info(M)-info(probs))/r**2
            C = [[sum(u[x[j]]*vv[G[i]] for i,x in enumerate(words))/9
                  for j in range(2)] for vv in v]
            trace = sum(z*z for row in C for z in row)
            det = (C[0][0]*C[1][1]-C[0][1]*C[1][0])**2
            a = (trace+sqrt(max(0.,trace**2-4*det)))/2
            b = trace-a
            V = a*(1-a)+b*(1-b)
            if a > 124/125:
                e = min(sum(G[i]!=p[x[j]] for i,x in enumerate(words))/9
                        for p in permutations(letters) for j in range(2))
                assert e <= 14*V+1e-10 and g >= -140*V-1e-10
                assert e == 0
                counts["high"] += 1
            else:
                assert g >= .42-125*V-1e-10
                counts["low"] += 1
    assert counts == {"high": 12, "low": 1668}
    print("Numerical stress test only, 1680 balanced ternary rows:",dict(counts))
ternary()
