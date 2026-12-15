"""Certificado finito de separación para q=3. Python 3.10+ sin bibliotecas externas.
Las palabras se ordenan lexicográficamente con dígitos 0, 1, 2.
Los decimales en pantalla son orientativos. Las comparaciones usan fracciones.
"""
if not __debug__:
    raise RuntimeError("Se requieren las comprobaciones de assert. Quite -O.")
from itertools import combinations, product, permutations
from collections import Counter
from fractions import Fraction as Q
from math import factorial

abc = range(3)
words = list(product(abc, repeat=2))
parts = []
for tail in product(abc, repeat=8):
    p = (0,) + tail
    if all(p.count(i) == 3 for i in abc) and p.index(1) < p.index(2):
        parts.append(p)
assert len(parts) == 280

# Una partición por órbita de reetiquetado de la salida.
# H es la matriz de las correlaciones de primer grado.
def spectral(p):
    vectors = {b: [sum(z == b and w[j] == a for z,w in zip(p,words))-1
                   for j in range(2) for a in abc] for b in abc}
    H = {(a,b): Q(sum(x*y for x,y in zip(vectors[a],vectors[b])),27)
         for a,b in product(abc, repeat=2)}
    E = {(a,b): Q(3*(a==b)-1,9)-H[a,b] for a,b in H}
    value = 3*sum(E[a,a] for a in abc) - Q(9,2)*sum(x*x for x in E.values())
    assert value == 1-Q(9,2)*sum(x*x for x in H.values())
    return value

v = {p: spectral(p) for p in parts}
err = {(p,j): min(sum(z != s[w[j]] for z,w in zip(p,words))
                   for s in permutations(abc)) for p in parts for j in range(2)}
table = Counter()
for p,t in combinations(parts,2):
    if len(set(zip(p,t))) != 9:
        continue
    d = min(err[p,j]+err[t,1-j] for j in range(2))
    if d == 0:
        assert v[p]+v[t] == 0
    else:
        table[9*(v[p]+v[t])/d] += 72
assert sum(table.values()) + 72 == factorial(9)
assert min(table)==Q(49,36) and table[min(table)]==3240
print("n=2, coeficiente mínimo y multiplicidad",min(table),table[min(table)])

def check3(code):
    omega = list(product(abc, repeat=3))
    assert sorted(code)==list(range(27))
    out = [omega[x] for x in code]
    def row(i):
        p=[w[i] for w in out]
        C=[[sum(z==b and x[j]==a for z,x in zip(p,omega))-3
             for j in range(3) for a in abc] for b in abc]
        H=[[Q(sum(x*y for x,y in zip(s,t)),243) for t in C] for s in C]
        L=1-Q(9,2)*sum(v*v for t in H for v in t)
        cost=[min(sum(z!=s[x[j]] for z,x in zip(p,omega))
                   for s in permutations(abc)) for j in range(3)]
        return L,cost
    values,costs=zip(*(row(i) for i in range(3)))
    D=Q(min(sum(costs[i][p[i]] for i in range(3)) for p in permutations(abc)),27)
    print("n=3",D,values,costs,sum(values)/D)
    return D,sum(values)/D

# La búsqueda del testigo fue heurística. Basta verificar esta lista fija.
code=[19,22,0,4,13,9,3,21,14,7,1,6,16,10,15,12,5,11,25,18,26,24,2,17,20,23,8]
dist3,spec3=check3(code)
assert (dist3,spec3)==(Q(41,27),Q(1453,1107)) and spec3<min(table)
from functools import lru_cache
from math import prod

@lru_cache(None)
def log_interval(x):
    z=(x-1)/(x+1)
    assert abs(z)<1
    s=2*sum(z**j/j for j in range(1,48,2))
    e=2*abs(z)**49/(49*(1-z*z))
    return s-e,s+e

def fixed(d):
    # r=1/d, matriz entera con denominador 3d.
    def info(masses):
        bounds=[(p,log_interval(9*p)) for p in masses]
        assert sum(p for p,_ in bounds)==1
        return tuple(sum(p*pair[i] for p,pair in bounds) for i in range(2))
    def K(a,b):
        return d-1+3*(a==b)
    base=info([Q(K(a,b),9*d) for a,b in product(abc,repeat=2)])
    def cost(p,n):
        omega=list(product(abc,repeat=n))
        entries=[0]*9
        for x,a in zip(omega,p):
            for y,b in zip(omega,p):
                entries[3*a+b]+=prod(K(i,j) for i,j in zip(x,y))
        L,H=info([Q(t,(9*d)**n) for t in entries])
        return base[0]-H,base[1]-L
    price={p:cost(p,2) for p in parts}
    edges=[(p,t,min(err[p,j]+err[t,1-j] for j in range(2)))
           for p,t in combinations(parts,2) if len(set(zip(p,t)))==9]
    assert len(edges)==5040 and sum(m==0 for _,_,m in edges)==1
    m2=tuple(min(9*(price[p][j]+price[t][j])/m for p,t,m in edges if m) for j in range(2))
    omega=list(product(abc,repeat=3))
    values=[cost([omega[k][j] for k in code],3) for j in range(3)]
    m3=tuple(sum(v[j] for v in values)/dist3 for j in range(2))
    print("r=1/"+str(d),[(float(l),float(h)) for l,h in [m2,m3]],m3[1]<m2[0])
    return m2,m3

m2,m3=fixed(4)
assert Q("0.06974823300303")<m2[0]<=m2[1]<Q("0.06974823300304")
assert Q("0.06904939095396")<m3[0]<=m3[1]<Q("0.06904939095397")
assert m3[1]<m2[0]
for d in (10,100):
    m2,m3=fixed(d)
    assert m3[1]<m2[0]
print("Separación comprobada mediante intervalos racionales.")


# Extremo r que tiende a uno. Solo queda el nivel dos.
def second_trace(p):
    return Q(2,3) - Q(sum(
        (sum(z==b and w[j]==a for z,w in zip(p,words))-1)**2
        for b in abc for j in (0,1) for a in abc),27)
wt={p:second_trace(p) for p in parts}
vals=Counter()
for p,t in combinations(parts,2):
    if len(set(zip(p,t)))!=9:
        continue
    m=min(err[p,j]+err[t,1-j] for j in (0,1))
    if m:
        vals[9*(wt[p]+wt[t])/m]+=72
assert min(vals)==Q(2,3)
assert sum(vals.values())==factorial(9)-72
p,t=(0,0,0,1,1,2,1,2,2),(0,1,2,0,1,0,2,1,2)
assert len(set(zip(p,t)))==9
assert min(err[p,j]+err[t,1-j] for j in (0,1))==4
assert wt[p]==wt[t]==Q(4,27)
print("Extremo determinista, q=3 y n=2. Mínimo y multiplicidad",min(vals),vals[min(vals)])
