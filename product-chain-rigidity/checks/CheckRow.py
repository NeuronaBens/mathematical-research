"""Exact certificates for the Stein row inequality. Python 3.10+.
All decisions use rational numbers. No optimizer or external packages.
"""
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Execute without -O.")


def coeffs(vals):
    """Ordinary coefficients from values on 0,...,d by Lagrange interpolation."""
    d = len(vals)-1
    c = [Q(0)]*(d+1)
    for i, v in enumerate(vals):
        p = [Q(v)]
        for j in range(d+1):
            if i == j:
                continue
            p = [(a-j*b)/(i-j) for a, b in zip([0]+p, p+[0])]
        c = [a+b for a,b in zip(c,p)]
    return c


def cert(f, dx, dy):
    # Degree in alpha at most dx, degree in the second variable at most dy.
    first = [coeffs([f(i,j) for i in range(dx+1)]) for j in range(dy+1)]
    grid = [coeffs(col) for col in zip(*first)]
    for i in (dx+1, dx+3):
        for j in (dy+1, dy+3):
            assert f(i,j) == sum(c*i**k*j**l for k,row in enumerate(grid)
                                   for l,c in enumerate(row))
    m = min(map(min,grid))
    assert m > 0
    print("positive coefficients", (dx+1)*(dy+1), "minimum", m)
    return grid


def arctan_bounds(n):
    v = sum(Q((-1)**i,(2*i+1)*n**(2*i+1)) for i in range(6))
    return v, v+Q(1,13*n**13)


def D(a,h):
    return (h/2-2*a*h**2/3 + 3*h**3/8-4*a*h**4/15
            + 5*h**5/48-2*a*h**6/35+h**7/48-a*h**8/105)


def Dprime(a,h):
    return (Q(1,2)-4*a*h/3+9*h**2/8-16*a*h**3/15
            +25*h**4/48-12*a*h**5/35+7*h**6/48-8*a*h**7/105)


def shift_poly(a,z):
    H = 1-Q(31,25)*(1-z)
    return z*z*(1-a**4)*(1-(1-z)/1000)-D(a,H)*(z+a)*(z*z+a*a)


lo, hi = Q(7978,10000), Q(798,1000)
l, u = arctan_bounds(5)
r, s = arctan_bounds(239)
# Machin identity and the alternating-series bound.
pi_lo, pi_hi = 16*l-4*s, 16*u-4*r
assert pi_lo>0 and lo**2 < 2/pi_hi and 2/pi_lo < hi**2
assert (1+3*lo**4) > Q(3721,1000)*(1-lo**4)
print("alpha bracket and tangent verified")


def alpha(t):
    return (lo+hi*t)/(1+t)


# Rational substitution of intervals by the nonnegative half-line.
def derivative_poly(t,v):
    return (1+t)*(1+v)**7 * Dprime(alpha(t), Q(v,1+v))


def gap_poly(t,v):
    z = (Q(79,100)+v)/(1+v)
    a = alpha(t)
    assert shift_poly(a,Q(1)) == 0
    return (1+t)**4*(1+v)**10 * shift_poly(a,z)/(1-z)


cert(derivative_poly, 1, 7)
cert(gap_poly, 4, 10)

# Original 2/5 argument. After division by 1-t the degree is seven.
def old_bound(j):
    t = Q(81,100)+j
    return ((19*t*t-15*t)**3-4*(5*t*t-3)**4)/(1-t)


p = coeffs([old_bound(j) for j in range(8)])
assert all(c>0 for c in p)
assert old_bound(8)==sum(c*8**j for j,c in enumerate(p))
assert Q(3,5)-Q(9,10)**4/5-16*Q(9,10)**3/25 > 0
print("Original 2/5 polynomial verified")

# The paper also presents a shorter univariate certificate. Check every
# printed floor and the auxiliary factorization, independently of the grid.
def reduced_P(v):
    return (1+v)**7 * Dprime(hi, Q(v,1+v))


def reduced_Q(v):
    return (1+v)**11 * shift_poly(hi, (Q(79,100)+v)/(1+v))


def floors(f, degree):
    c = coeffs([f(j) for j in range(degree+1)])
    for y in (degree+1, Q(3,5), -2):
        assert sum(k*y**i for i,k in enumerate(c)) == f(y)
    return tuple(k*1000//1 for k in c)


assert floors(reduced_P,7) == (500,2436,5241,6313,4586,1971,497,42)
assert floors(reduced_Q,10) == (1,23,120,363,707,930,837,507,197,44,4)
# Two polynomials of degree at most eight compared at nine arguments.
for k in range(9):
    x = Q(k,8)
    assert 1680*D(1,x) == x*(1-x)*(
        840-280*x+x**2*(350-98*x)+x**4*(77-19*x)+16*x**6)
print('C: both printed coefficient lists and the factorization verified.')
