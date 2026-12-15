"""Exact checks for pages 5 to 9 of the audit. Python 3.10+. No external libraries."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import comb

if not __debug__:
    raise RuntimeError("Please run without -O")

def maj(x):
    return 1 if x.bit_count() >= 5 else -1

def nine():
    domain = range(512)
    assert all(sum(maj(x)*(2*((x>>j)&1)-1) for x in domain) == 140 for j in range(9))
    # Read the majority sign and eight relative signs.
    images = {(maj(x), tuple(((x>>j)^x)&1 for j in range(1,9))) for x in domain}
    assert len(images) == 512
    r = [sum(maj(x)*maj(x^((1<<d)-1)) for x in domain) for d in range(10)]
    assert r == [512,232,232,72,72,-72,-72,-232,-232,-512]
    a = Q(35,128)
    c = (1-(9*a*a)**2)/(1-a)
    assert c == Q(146884831,195035136) < Q(34911,45056)
    assert min(map(abs,r))*Q(128,512) == 18
    print("Majority on nine inputs:", c, "inner products:", r)

def algebra():
    # Independent coefficient check by rational interpolation.
    v = [Q(2277801,64000000), Q(3999020787,400000000), Q(2652891561,4000000),
         Q(883467,64), Q(2802951,80), Q(144945,4), Q(16675), Q(2500)]
    for k in range(9):
        t = Q(k,8)
        assert (19*t*t-15*t)**3-4*(5*t*t-3)**4 == (
            (1-t)*sum(a*(t-Q(81,100))**i for i,a in enumerate(v)))
    assert min(v)>0 and Q(3,5)-Q(1,5)*Q(9,10)**4-Q(16,25)*Q(9,10)**3>0
    print("Degree-eight polynomial and small-mass test passed.")

def corr(n,f):
    dom = list(product([-1,1],repeat=n))
    assert len({f(x) for x in dom})==len(dom)
    return [[Q(sum(f(x)[i]*x[j] for x in dom), len(dom))
             for j in range(n)] for i in range(n)]

def ratio(a):
    n=len(a)
    l=max(sum(abs(a[i][p[i]]) for i in range(n)) for p in permutations(range(n)))
    return (n-sum(sum(x*x for x in row)**2 for row in a))/(n-l)

def selector():
    f = [lambda x: (x[0]*x[1],x[1]),lambda x: (x[1],-x[0]),lambda x: (x[0],x[0]*x[1])]
    a = [corr(2,g) for g in f]
    mix = [[(2*a[0][i][j]+a[1][i][j]+a[2][i][j])/4 for j in range(2)] for i in range(2)]
    def lift(x):
        b, c = x[2:]
        slot = 0 if b==1 else (1 if c==1 else 2)
        return f[slot](x[:2]) + (b,c)
    full = corr(4,lift)
    assert full == [mix[0]+[0,0],mix[1]+[0,0],[0,0,1,0],[0,0,0,1]]
    assert ratio(full)==ratio(mix)
    print("Selector, 16 inputs:",ratio(mix))

nine()
algebra()
selector()

def dual():
    dom = list(product((-1,1),repeat=3))
    def hx(x):
        return tuple(sum(x)-2*v for v in x)
    def vote(x):
        return tuple(1 if v>0 else -1 for v in hx(x))
    A = corr(3,vote)
    assert all(A[i][j] == Q(1 if i!=j else -1,2) for i,j in product(range(3),repeat=2))
    mass=0
    for x in dom:
        u=Q(29,24)*sum(map(abs,hx(x)))
        score=lambda y:Q(29,24)*sum(a*b for a,b in zip(hx(x),y))
        assert all(score(y)<=u for y in dom) and score(vote(x))==u
        mass+=u
    assert mass/8 == Q(87,16) == 3*(1-Q(7,8))+9*Q(9,16)
    print("Dual check at B=3H/8:",mass/8)

dual()
