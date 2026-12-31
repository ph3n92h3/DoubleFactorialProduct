from bounds import *
from math import prod,log2
from flint import fmpz_mat
import gmpy2 as g
from time import perf_counter
import sys,json

def best(box,x,y,extra=0):
    D=box.D
    s=0
    avail=[]
    for i in range(min(112,box.n)):
        p=P[i]
        if i==0:e=x
        else:
            a,b=plane(box.n,i)
            e=max(col(i)[box.r],ceildiv(box.F-a*y,b))
        e-=factval(D-1,p)
        if e<=0:break
        s+=e*log2(p)
        k=i+1
        need=(k-1)*(log2(D-1)+log2(k)-1.4+k*.023+extra)+6
        avail.append((s-box.h-need,k))
        if avail[-1][0]>=1:return avail[-1]
    return max(avail,default=(-1e10,0))

def partition(box,extra=0):
    x=box.low
    out=[]
    while x<=box.high:
        val,k=best(box,x,x,extra)
        if val<0:return None
        y=x
        b=box.high+1
        while b>y+1:
            t=(b+y)//2
            score,j=best(box,x,t,extra)
            if score>=0:y,k=t,j
            else:b=t
        out.append((x,y,k))
        x=y+1
    return out

def gap(q,H,D,K,delta=.97):
    k=len(q)
    M=prod(q)
    S=isqrt(k)
    A=fmpz_mat(k,k)
    z=[g.invert(M//u,u) for u in q[1:]]
    for i in range(k-1):
        A[i,i]=S
        A[i,k-1]=int(((z[i]<<(K+1))//q[i+1]+1)//2)
    A[k-1,k-1]=1<<K
    B=A.lll(delta=delta)
    C=B.transpose().solve(fmpz_mat(k,1,[0]*(k-1)+[1<<K]))
    for j in reversed(range(k)):
        h=abs(g.mpz(int(C[j,0].numerator)))
        if h%2==0:continue
        if (h<<H)>=M:continue
        if (h<<H)+2*(D-1)*sum(min(a*h%u,-a*h%u)*(M//u) for a,u in zip(z,q[1:]))<M:
            return int(h)
    return None

def solve(box,x,y,k):
    q=[]
    for j,e in enumerate(box.powers(x,y,112)):
        if e<=0:break
        q.append(g.mpz(P[j])**e)
        if len(q)<k:continue
        K=prod(q).bit_length()-box.h-1
        if K<=0:continue
        if len(q)==1:return [x,y,1,1]
        K=min(K,int(len(q)*(log2(box.D-1)+5+len(q)*.04))+12)
        h=gap(q,box.h,box.D,K)
        if h:return [x,y,len(q),h]
        if len(q)>=k+3:break
    return None

def info(l,d,D):
    box=Box(l,l+1,d,D)
    a=partition(box)
    print(l,d,box.r*2+1,box.n*2+1,box.low,box.high, a or ([] if a==[] else min((best(box,x,x),x) for x in range(box.low,box.high+1,1+(box.high-box.low)//80))))
if __name__=='__main__':
    for l in (16,25,40,75,120,250,500,900,1200,1500,2000,2500,3000,4000,5000,6000,8000,12500,18000,24000,40000,50000,55000):info(l,2,2)
