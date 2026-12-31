from find import *
from planes import extra
def witness(box,x,y,z,w,strict=False):
    es=extra(box,x,y,z,w,min(72,box.n))
    q=[]
    choices=[]
    for j,e in enumerate(es):
        if e<=0:break
        q.append(g.mpz(P[j])**e)
        K=prod(q).bit_length()-box.h-1
        k=j+1
        val=K-((k-1)*(log2(k)-1.4+k*.023)+6)
        if k==1 and K>=0:return [x,y,z,w,1,1]
        if k>=2 and K>=1:
            choices.append((val,k,K))
            if val>max(3,k*.4):break
    if choices:
        v,k,K=max(choices)
        if v>-k*(1.1 if strict else .32)-2:
            for val,k,K in sorted(choices,reverse=True)[:(6 if strict else 1)]:
                h=gap(q[:k],box.h,2,min(K,12*k+8))
                if h:return [x,y,z,w,k,h]
    if strict or box.l<150:
        for k in range(1,min(20 if strict else 14,len(q))+1):
            if prod(q[:k]).bit_length()-box.h>=k+3:return [x,y,z,w,k,0]
    return None

def cover(box,x,y,z,w,out):
    z=max(z,box.powers(x,y,2)[1])
    w=min(w,y)
    if x>y or z>w:return True
    row=witness(box,x,y,z,w,x==y and z==w)
    if row:
        out.append(row)
        return True
    if x==y and z==w:
        return False
    if x<y and (z==w or y-x>=w-z or w-z>=x//4 and y-x>x//6):
        m=(x+y)//2
        return cover(box,x,m,z,w,out) and cover(box,m+1,y,z,w,out)
    m=(z+w)//2
    return cover(box,x,y,z,m,out) and cover(box,x,y,m+1,w,out)

def produce(lo,hi,name):
    start=perf_counter()
    l=lo
    with open(name,'w') as fp:
        while l<hi:
            step=min(hi-l,1+int(l*.042))
            while True:
                box=Box(l,l+step,2,2)
                out=[]
                if cover(box,box.low,box.high,0,box.high,out):break
                if step==1:
                    print("FAILED",l,flush=True)
                    return
                step=max(1,step//2)
            print(json.dumps([l,l+step,2,2,out]),file=fp,flush=True)
            print(l,step,len(out),round(perf_counter()-start,2),flush=True)
            l+=step
if __name__=='__main__':produce(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])

