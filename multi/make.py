from find import *

def run(l,end,d,D,filename):
 start=perf_counter()
 with open(filename,'w') as f:
    while l<end:
        step=min(end-l,1+int(l*.095))
        while True:
            box=Box(l,l+step,d,D)
            part=partition(box,.35)
            if part==None:part=partition(box,-.25)
            rows=[]
            if part!=None:
                for x,y,k in part:
                    row=solve(box,x,y,k)
                    if row is None:break
                    rows.append(row)
                else:break
            if step==1:
                print('failed',l,d,part,flush=True)
                return
            step=max(1,step*2//3)
        print(json.dumps([l,l+step,d,D,rows]),file=f,flush=True)
        print(l,l+step,d,D,len(rows),[r[2] for r in rows],round(perf_counter()-start,1),flush=True)
        l+=step
if __name__=='__main__':
 run(*map(int,sys.argv[1:5]),sys.argv[5])
