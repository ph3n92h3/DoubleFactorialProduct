"""Exhaust all odd non-recurrence blocks. Run with Python 3.10 or newer."""
from pathlib import Path
import json
from math import prod
from planes import Box, extra, P, require, lo_pair, lo_all, up, t3

try:
    from gmpy2 import mpz as integer
except ImportError:
    integer = int

root=Path(__file__).resolve().parent
solutions=set()
counts={"bands":0,"gaps":0,"crt":0,"endpoints":0}

def inspect(c,d):
    b=c-2*d
    if b<3 or c%2==0:return
    counts["endpoints"]+=1
    w=prod(range(b+2,c+1,2))
    # Every prime in a representation occurs in some j!! dividing w.
    rem=w
    f=1
    for j in range(3,b+1,2):
        f*=j
        if w%f:break
        while rem%j==0:rem//=j
    if rem!=1:return
    def split(res,cap,xs):
        if res==1:
            solutions.add((c,(b,*xs)))
            return
        f=1
        for j in range(3,cap+1,2):
            f*=j
            if res%f:break
            split(res//f,j,xs+[j])
    split(w,b,[])

def small():
    # A prime in the block would exceed b and could not divide the product.
    primes=set(P)
    for c in range(7,1<<16,2):
        d=1
        while c-2*d>=3 and c-2*d+2 not in primes:
            if d>=2:inspect(c,d)
            d+=1
    require(solutions=={(27,(23,5,5,3))})

def direct(box,exps):
    # Enumerate compatible values of c, with c odd already imposed.
    residues=[1]
    M=2
    for p,e in zip(P,exps):
        if e<=0:continue
        q=p**e
        inv=pow(M,-1,q)
        residues=[r+M*((2*j-r)*inv%q) for r in residues for j in range(min(q,box.D))]
        M*=q
        if M>=1<<box.h:break
    for r in residues:
        for c in range(r,1<<box.h,M):
            if c>=1<<box.l:
                for d in range(box.d,box.D+1):inspect(c,d)
    counts["crt"]+=1

def gap(box,exps,a):
    require(a>0 and a%2==1 and len(exps)>0 and min(exps)>0)
    qs=[integer(p)**e for p,e in zip(P,exps)]
    M=prod(qs)
    total=integer(a)<<box.h
    for q in qs[1:]:
        b=M//q
        v=(a*pow(b,-1,q))%q
        total+=2*(box.D-1)*min(v,q-v)*b
    require(total<M)
    counts["gaps"]+=1

def band(l,h,d,D,rows):
    require(l<h and 2<=d<=D<=64)
    counts["bands"]+=1
    box=Box(l,h,d,D)
    if box.low>box.high:
        require(not rows)
        return
    if all(len(row)==4 for row in rows):
        cursor=box.low
        for x,y,k,a in rows:
            require(cursor==x<=y<=box.high and 1<=k<=len(P))
            gap(box,box.powers(x,y,k),a)
            cursor=y+1
        require(cursor==box.high+1)
        return
    require(d==D==2)
    # For each possible T3, the listed T5 intervals must cover its entire
    # range, from the exact-T3 lower estimate through T3 itself.
    intervals={x:[] for x in range(box.low,box.high+1)}
    for x,y,z,w,k,a in rows:
        require(box.low<=x<=y<=box.high and z<=w and 1<=k<=len(P))
        for t in range(x,y+1):intervals[t].append((z,w))
        exps=extra(box,x,y,z,w,k)
        if a:gap(box,exps,a)
        else:direct(box,exps)
    for t,parts in intervals.items():
        pos=box.powers(t,t,2)[1]
        for z,w in sorted(parts):
            if z<=pos:pos=max(pos,w+1)
        require(pos>t)

def file(name,start,end,d,D):
    cursor=start
    for line in (root/name).read_text().splitlines():
        l,h,b,B,rows=json.loads(line)
        require((l,b,B)==(cursor,d,D))
        band(l,h,d,D,rows)
        cursor=h
    require(cursor==end)
    print(name, "verified",flush=True)

def main():
    require(all(2*up[i]<=35*256*t3[i] for i in range(1,500)))
    require(all(up[i]<=21*256*t3[i] for i in range(1,1501)))
    require(all(up[i]<=34*256*t3[i] for i in range(1,len(up))))
    require(t3[1500]>731)
    small()
    for d in range(2,65):
        for l in range(16,100 if d==2 else 64,4):
            box=Box(l,l+4,d,d)
            for x in range(box.low,box.high+1):
                direct(box,box.powers(x,x,40))
    print("small endpoints",solutions,counts,flush=True)
    file("boxes.jsonl",100,1500,2,2)
    file("pairs.jsonl",1500,len(lo_pair),2,2)
    start=3
    for D in [3,5,8,16,32,64]:
        file("d%d.jsonl"%start,64,(len(lo_all)+3)//2,start,D)
        start=D+1
    require(solutions=={(27,(23,5,5,3))})
    print(counts,solutions)
if __name__=="__main__":main()

