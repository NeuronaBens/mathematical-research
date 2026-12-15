import numpy as np, time, math
from numba import njit
@njit
def walk(i,tot,sq,row,vals,cnt,L,d,result):
    m=len(row)
    top=min(row[i-1] if i else d,L[i]-tot)
    for k in range(top,-1,-1):
        if sq+(m-i)*k*k < (d*d*46+99)//100: break
        if sq+k*k>d*d:continue
        sm=0
        for j in range(1<<i):
            sm+=max(vals[i,j],k)
        if sm*d < (sq+k*k)*(1<<i):continue
        row[i]=k
        cnt[i]+=1
        if i<m-1:
            for j in range(1<<i):
                vals[i+1,j]=vals[i,j]+k
                vals[i+1,j+(1<<i)]=abs(vals[i,j]-k)
            walk(i+1,tot+k,sq+k*k,row,vals,cnt,L,d,result)
        elif cnt[i]<=result.shape[0]:
            result[cnt[i]-1,:]=row

def compute(n=8,d=64):
    l=np.array([int(d*sum(math.comb(i,k)*abs(2*k-i) for k in range(i+1))/(2**i)) for i in range(1,n+1)])
    print('prefix',l)
    st=time.time()
    vals=np.zeros((n,1<<n),dtype=np.int32)
    cnt=np.zeros(n,np.int64)
    result=np.empty((40900000,n),dtype=np.uint8)
    walk(0,0,0,np.zeros(n,np.int32),vals,cnt,l,d,result)
    print('nodes',cnt,time.time()-st)
    assert cnt[-1]==40825552
    return result[:cnt[-1]]
profiles_array = compute()

from Verify import P, Q, njit, np
import time

@njit
def compress(a):
    seen=0
    groups={(0,0,0):0}
    for idx in range(len(a)):
        r=a[idx]
        if r[0]==64 or (r[0]==20 and r[6]==20):continue
        index=0
        invalid=False
        for h in range(8):
            index+=r[h]
            if h==2 or h==4 or h==6:
                z=96 if h==2 else (120 if h==4 else 140)
                c=z//(h+1)
                if index+r[h+1]>z or index+r[0]>z+c or index+c>z+r[h]:
                    invalid=True;break
        if invalid:continue
        seen+=1
        W=0;M=0;R=0
        for k in r:
            b=np.int64(k)
            W+=b*b;M+=b*P[b];R+=P[b]
        assert R<700000
        # Slightly stronger crude test with 0.775 in place of C0.
        den=5*4096;num=4096+4*W
        if (den*den-num*num)*44800000*40>31*(44800000-M)*den*den:
            continue
        cnt=np.zeros(141,np.int32)
        cnt[r[0]]=1
        top=int(r[0])
        for k in r[1:]:
            nxt=np.zeros_like(cnt)
            for i in range(top+1):
                if cnt[i]:
                    nxt[i+k]+=cnt[i]
                    nxt[abs(i-np.int64(k))]+=cnt[i]
            top+=k
            cnt=nxt
        # Take the smallest number of large scores whose sum reaches 2W.
        needed=2*W
        nonzero=0
        for h in range(140,0,-1):
            used=min(cnt[h],(needed+h-1)//h)
            needed-=used*h
            nonzero+=used
            if needed<=0:break
        assert needed<=0
        j=(128-nonzero)//2
        h=140-index+r[7]
        T=max(0,20-h)**2+21*max(0,4-h)**2
        Z=min(64*j,16*j*j,4096-W-T)
        if W==2600 and r[0]==20 and r[5]==20 and r[6]==10 and r[7]==10:Z=min(Z,520)
        assert Z>=0
        # Another sufficient test using the endpoint score.
        num=625*W+125*Z+25*(4096-W-Z-T)+T
        y=(num*1000000+2559999)//2560000
        if 1000000-(y*y+999999)//1000000 > (775000*(44800000-M)+44799999)//44800000:
            continue
        key=(W,Z,T)
        prev=groups.get(key,44800000)
        if M<prev:groups[key]=M
    return groups,seen

def chk(key,q):
    w,z,t=[Q(v,4096) for v in key]
    m=Q(q,44800000)
    Y=w+z/5+(1-w-z-t)/25+t/625
    x=1-w*w-(1-m)*Q(34911,45056)
    b=2*w*z
    c=(1-Y**4)/6-25*(Y**2-w**2-b/5)+(1-m)*Q(3,40)
    r=Q(1,5) if c<=0 else min(Q(1,5),b/(2*c))
    return x-b*r+c*r*r
g,n=compress(profiles_array)
print('Groups',len(g)-1,'n',n)
gap,key=min((chk(k,v),k) for k,v in g.items() if k[0])
print('min',gap,key)
assert gap>0 and n==39808892
