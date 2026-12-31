"""Integer bounds shared by the certificate search and replay."""
from bisect import bisect_left
from functools import lru_cache
from math import isqrt

def require(b):
    if not b:
        raise ValueError("failed certificate check")

def ceildiv(a,b):
    return -(-a//b)

LIMIT=100000
def sieve(n):
    ok=bytearray([1])*n
    for p in range(2,isqrt(n)+1):
        if ok[p]:
            ok[p*p::p]=bytes(len(range(p*p,n,p)))
    return [p for p in range(3,n,2) if ok[p]]

P=sieve(LIMIT)
def val(n,p):
    t=0
    while n:
        n//=p
        t+=(n+1)//2
    return t

def factval(n,p):
    t=0
    while n:
        n//=p
        t+=n
    return t

# Directed bounds, in units of 1/256 bit. Index i denotes (2i+1)!!.
up=[0]
lp={}
for u in range(3,LIMIT,2):
    lp[u]=(u**256).bit_length()
    up.append(up[-1]+lp[u])
down=[a-i for i,a in enumerate(up)]
size=len(up)-1
@lru_cache(None)
def col(j):
    p=P[j]
    return [val(2*i+1,p) for i in range(size+1)]
t3=col(0)

# The row sum from Ju, Eq. (base-row), for the two cyclic placements.
levels=[1,2,3,4,5,6,7,8,10,12,15,20,25,30,40,50,60,80,100,120]
costs=[89192,87016,83815,80614,77413,74334,71750,69208,64125,59043,52000,43248,36332,30324,20953,12477,4447,3335,2668,2223]

def upper(price):
    # For log2 c >= 162 the first fee applies. For [64,162) use
    # the largest of the first three fees, and below 64 use 64.
    def cap(fee):
        return ((2*fee+41860)*256+price)//(39022*256)
    return max(64, min(161,cap(917711)), cap(840075))

def height_caps():
    # upper bound for floor(log2 c), for each possible largest residual index m.
    theta=0
    changes=[0]*(size+1)
    for p in P:
        changes[p//2]+=costs[0]*lp[p]
        if p>=7:
            for j in range(1,len(levels)):
                k=p*(2*levels[j]-1)//2
                if k>size:break
                changes[k]+=(costs[j]-costs[j-1])*lp[p]
    w=0
    primes=set(P)
    out=[0]
    for i in range(1,size+1):
        if 2*i+1 in primes:theta+=lp[2*i+1]
        w+=changes[i]
        standard=upper(89192*theta)
        pair=upper(w)
        out.append((standard,pair))
    return out

caps=height_caps()
def inverse_caps(pair):
    a=[]
    for i in range(1,size+1):
        h=caps[i][1 if pair else 0]
        if h>=len(a):
            a.extend([i]*(h+1-len(a)))
    return a
lo_pair=inverse_caps(True)
lo_all=inverse_caps(False)

@lru_cache(None)
def slope(n):
    return max(ceildiv(up[i],t3[i]) for i in range(1,n+1))

@lru_cache(None)
def plane(n,j):
    a=slope(min(n,P[j]//2-1))
    b=max((ceildiv(up[i]-a*t3[i],col(j)[i]) for i in range(P[j]//2,n+1)),default=0)
    return a,max(1,b)

def cap_index(h,D):
    n=bisect_left(down,256*h*D)-1
    step=max(1,n//24)
    return min(size,ceildiv(n,step)*step)

class Box:
    def __init__(self,l,h,d,D):
        self.l,self.h,self.d,self.D=l,h,d,D
        self.F=256*d*(l-1)
        lo=lo_pair if D==2 else lo_all
        index=l if D==2 else 2*l-2
        self.r=lo[index] if index<len(lo) else size+1
        self.n=cap_index(h,D)
        if self.r>self.n:
            self.low,self.high=1,0
            return
        self.low=max(t3[self.r],ceildiv(self.F,slope(self.n)))
        self.high=h*256//(lp[3]-1)+factval(D-1,3)
    def powers(self,x,y,k):
        ret=[x-factval(self.D-1,3)]
        for j in range(1,k):
            a,b=plane(self.n,j)
            ret.append(max(col(j)[self.r],ceildiv(self.F-a*y,b))-factval(self.D-1,P[j]))
        return ret


