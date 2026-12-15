"""Exact certificates for Paper IV. Python 3.10+, standard library only.
All tests run with integers or fractions. No search, random seed or solver needed.
"""
import itertools as it
from fractions import Fraction as Q
from math import factorial, comb

if not __debug__:
    raise RuntimeError("Run without -O. The checks use assertions.")

WEIGHTS = (0, 0,1941,1941,2847,3754,5125,6359,7414,8630,10000,11796,
           13647,14380,15941,18753,21077,20618,22851,24572,27337,29667,
           32378,35496,39083,42037,45584,49253,51729,54538,56881,62663,70000)
C = Q(34911,45056)
assert C == (1-Q(175,256)**2)/(1-Q(5,16))
assert all(x >= 0 for x in WEIGHTS) and len(WEIGHTS)==33

def prefix_limit(k):
    return 32 * sum(comb(k,j)*abs(k-2*j) for j in range(k+1))//(1<<k)

def profiles():
    # Absolute dot products for the 64 antipodal classes.
    limits = [prefix_limit(k) for k in range(1,8)]
    assert limits == [32,32,48,48,60,60,70]
    def go(row,total,ss,dots,top):
        n=len(row)
        if n==7:
            v=[abs(d) for d in dots]
            if sum(v)>=2*ss:
                yield row,ss,v
            return
        for k in range(min(top,limits[n]-total)+1):
            if ss+k*k>1024: break
            z = [k] if not n else [x+k for x in dots]+[x-k for x in dots]
            yield from go(row+(k,),total+k,ss+k*k,z,k)
    yield from go((),0,0,[],32)

def check_seven():
    count=equal=0
    margin=[None,None]
    for row,w,v in profiles():
        count+=1
        assert sum(WEIGHTS[k] for k in row)<=70000, row
        m=sum(k*WEIGHTS[k] for k in row)
        D=32*70000
        if row==(32,0,0,0,0,0,0):
            assert w==1024 and m==D
            equal+=1
            continue
        if row==(10,)*7:
            assert w==700 and m*16==D*5 and sum(v)==2*w and min(v)>0
            equal+=1
            continue
        # Even pairs cost their whole absolute dot product from the slack.
        slack=sum(v)-2*w
        h=0
        for t in sorted(v):
            if t>slack: break
            slack-=t
            h+=1
        j=h//2   # balance makes the number of even pairs even
        # w is 1024 W_1. z is an integer upper bound for 1024 W_2.
        z=min(32*j,12*j*j,1024-w)
        assert z>=0 and m<D
        # Y_s = (w + z*s + (1024-w-z)*s^2)/1024
        for b,(p,q) in enumerate(((9,50),(1,5))):
            x=w*q*q+z*p*q+(1024-w-z)*p*p
            y=1024*q*q
            # Lower bounds on 2 loss / r^2 for the two closed subintervals.
            A=y*y-x*x
            B=y*y
            if b:
                A=A*15000*y*y + 81*(y**4-x**4)
                B=B*15000*y*y
            # Test strict inequality A/B > C*(1-m/D).
            gap=A*D*C.denominator-B*C.numerator*(D-m)
            assert gap>0, (row,w,z,m,b)
            if margin[b] is None or gap<margin[b][0]:
                margin[b]=(gap,row,B)
    assert count==230705 and equal==2
    print("Seven-site profiles:",count,"strict:",count-equal)
    for gap,row,B in margin:
        print("Minimum slack",Q(gap,B*D*C.denominator),"at",row)

# The four-variable polytope. Each tuple means dot(first five, v) <= sixth.
# The coordinates of v are a,b,c,d,u. Padding with formal zeros is allowed.
FACETS = [
    (1,1,0,0,0,1), (2,2,2,2,0,3), (0,0,0,0,1,1),
    (1,0,0,0,-1,0), (2,2,2,0,-2,1), (4,4,4,4,-8,1), (8,4,4,4,-4,5),
    (-1,1,0,0,0,0), (0,-1,1,0,0,0), (0,0,-1,1,0,0), (0,0,0,-1,0,0)]
REGIONS = [
    [(8,0,0,0,0,5)],
    [(-8,0,0,0,0,-5),(3,0,0,0,0,2),(0,0,0,-6,0,-1)],
    [(-8,0,0,0,0,-5),(3,0,0,0,0,2),(0,0,0,6,0,1)],
    [(-3,0,0,0,0,-2)]]

def solve(rows):
    r=[list(map(Q,t)) for t in rows]
    for i in range(5):
        j=next((j for j in range(i,5) if r[j][i]),-1)
        if j<0:
            return None
        r[i],r[j]=r[j],r[i]
        r[i]=[t/r[i][i] for t in r[i]]
        for j in range(5):
            if j!=i and r[j][i]:
                r[j]=[y-r[j][i]*z for y,z in zip(r[j],r[i])]
    return tuple(t[5] for t in r)

def vertices(extra):
    constraints=FACETS+extra
    result=set()
    for subset in it.combinations(constraints,5):
        v=solve(subset)
        if v and all(sum(x*y for x,y in zip(line,v))<=line[5] for line in constraints):
            result.add(v)
    return result

def check_four():
    for mode,extra in enumerate(REGIONS):
        vt=vertices(extra)
        assert len(vt)==[30,28,42,23][mode]
        print("Region",mode+1,"vertices",len(vt))
        for v in sorted(vt):
            a,b,c,d,u=v
            w=a*a+b*b+c*c+d*d
            m=2*w/3
            if mode==2:
                m+=(2*a-1-Q(1,6))/12
            if mode==3:
                m=a-Q(2,3)*(1-a)*(Q(3,2)-a)
            assert 3*m>=2*w and 3*m>=6*w-2*u-1,(v,w,m)


def check_transition():
    # G = (selector price - majority price) / r^2. |T_d| <= 4.
    low,high=Q(424902080726,10**12),Q(424902080727,10**12)
    for r,sign in [(low,1),(high,-1)]:
        p,q=(1+r)/2,(3+r*r)/4
        partial=sum(r**(d-2)*(4*q**d-3*p**d-1)/(d*(d-1))
                    for d in range(2,41,2))
        error=4*r**40/(42*41*(1-r*r))
        assert sign*partial>error
    print("Unique crossing bracket: (0.424902080726, 0.424902080727)")

def bit(x,i):
    return 1 if x & (1<<i) else -1

def spectrum(code):
    n=(len(code)-1).bit_length()
    N=1<<n
    assert sorted(code)==list(range(N))
    weights=[]
    first=[]
    for i in range(n):
        row=[bit(x,i) for x in code]
        v=[Q(sum(y*(-1)**((x&s).bit_count()) for x,y in enumerate(row)),N)
           for s in range(N)]
        first.append([abs(v[1<<j]) for j in range(n)])
        weights.append(tuple(sum(v[s]**2 for s in range(N) if s.bit_count()==k)
                             for k in range(n+1)))
    M=max(sum(first[i][p[i]] for i in range(n)) for p in it.permutations(range(n)))
    return (n-M)/2,weights,first

def check_witnesses():
    for name,F,dist,weights in [
            ('shear',[0,1,3,2],Q(1,2),None),
            ('majority3',[0,1,2,4,3,5,6,7],Q(3,4),(0,Q(3,4),0,Q(1,4))),
            ('selector',[0,1,2,4,5,3,7,6],Q(1),(0,Q(1,2),Q(1,2),0))]:
        D,w,A=spectrum(F)
        assert D==dist and (w==[weights]*3 if weights else
                             sorted(w)==[(0,0,1),(0,1,0)])
        print(name,'distance',D,'weights',w[0])
    masks=[sum((((i&j).bit_count()%2)<<(j-1)) for j in range(1,8))
           for i in range(1,8)]
    assert masks==[85,102,51,120,45,30,75]
    F=[sum((((x^m).bit_count()>=4)<<i) for i,m in enumerate(masks)) for x in range(128)]
    assert all(F[F[x]]==x for x in range(128))
    D,w,A=spectrum(F)
    assert D==Q(77,32) and A==[[Q(5,16)]*7]*7
    assert w==[tuple(Q(n,256) for n in (0,175,0,35,0,21,0,25))]*7
    print("Hadamard7 distance",D,"weights",w[0])
    dots=[sum((1 if x.bit_count()>=4 else -1)*
              (1 if (x^((1<<d)-1)).bit_count()>=4 else -1)
              for x in range(128)) for d in range(8)]
    assert dots==[128,48,48,0,0,-48,-48,-128]
    # Each normalized row after the first is specified by a triple of plus signs.
    triples=[set(z) for z in it.combinations(range(7),3)]
    shapes=[f for f in it.combinations(triples,6)
            if all(len(a&b)==1 for a,b in it.combinations(f,2))]
    assert len(shapes)==210
    target=frozenset(frozenset(t) for t in shapes[0])
    orbit={frozenset(frozenset(p[i] for i in t) for t in target)
           for p in it.permutations(range(7))}
    assert len(orbit)==210 and all(frozenset(map(frozenset,f)) in orbit for f in shapes)
    count=len(shapes)*factorial(6)*128*64
    assert count==1238630400
    print("Normalized shapes",len(orbit),"labeled minimizers",count)

if __name__=="__main__":
    check_four()
    check_transition()
    check_witnesses()
    check_seven()
    print("All exact checks passed.")
