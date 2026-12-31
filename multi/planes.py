from bounds import *
@lru_cache(None)
def bundle(n,j):
    V=col(1);U=col(j)
    cut=min(n+1,P[j]//2)
    out=[]
    if cut<=2:return []
    amin=up[1]
    amax=slope(cut-1)
    for s in range(9):
        a=amin+ceildiv((amax-amin)*s,8)
        b=max(0,max(ceildiv(up[i]-a*t3[i],V[i]) for i in range(2,cut)))
        c=max((ceildiv(up[i]-a*t3[i]-b*V[i],U[i]) for i in range(cut,n+1)),default=0)
        out.append((a,b,max(c,1)))
    return out

def extra(box,x,y,z,w,k):
    # T3 in [x,y], T5 in [z,w].
    exps=box.powers(x,y,k)
    if k>=2:exps[1]=max(exps[1],z)
    for j in range(2,k):
        for a,b,c in bundle(box.n,j):
            exps[j]=max(exps[j],ceildiv(box.F-a*y-b*w,c))
    return exps

