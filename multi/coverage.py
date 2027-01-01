"""Build witnesses for CoverCheck from the existing ledgers and intervals.

No new search for solutions or moduli. Python chooses sufficient rows and
faces. The Lean kernel verifies their hypotheses, ranges and full coverage.
"""
from ast import literal_eval
from collections import defaultdict
import json
import re
from functools import lru_cache
from pathlib import Path
from planes import Box, P, bundle, col, extra, factval, plane, slope, t3, require

root = Path(__file__).resolve().parent
out = root.parent / 'CoverRows'
gaps = {}
direct = defaultdict(list)


def ledger(kind, prefix):
    body = (root.parent / (kind+'Ledger.lean')).read_text('utf8')
    names = re.findall(prefix+r'\d+_\d+', body.split(' := [', 1)[1].split(']', 1)[0])
    for path in sorted((root.parent / (kind+'Rows')).glob('S*.lean')):
        for line in path.read_text('utf8').splitlines():
            if line.startswith('def '):
                i, j = names.index(line.split()[1]), 0
            if line.startswith('⟨'):
                yield i, j, line[1:line.index('⟩')]
                j += 1


@lru_cache(None)
def power(q):
    for i,p in enumerate(P[:120]):
        if q % p == 0:
            e = 0
            while q%p == 0:
                q //= p
                e += 1
            require(q == 1)
            return i, e
    raise ValueError(q)


def load():
    for i,j,row in ledger('Gap','part'):
        h,D,rest = row.split(',',2)
        es = tuple((int(p),int(e)) for p,e in re.findall(r'Nat.pow (\d+) (\d+)',rest))
        require(all(p==P[t] for t,(p,e) in enumerate(es)))
        gaps[int(h),int(D),tuple(e for p,e in es)] = i,j
    for i,j,row in ledger('Direct','direct'):
        l,h,d,steps = literal_eval(row)
        terms = [power(q) for q,_ in steps]
        es = [0]*(terms[-1][0]+1)
        for t,e in terms:
            es[t]=e
        direct[l.bit_length()-1,h.bit_length()-1,d].append((i,j,es))


def arr(xs):
    return '['+','.join(map(str,xs))+']'


def tup(*xs):
    return '⟨'+','.join(map(str,xs))+'⟩'


class Certificate:
    def __init__(self, b, data):
        self.b = b
        self.data = data
        self.faces = []
        self.loss = [factval(b.D-1,p) for p in P[:120]]

    def force(self,j,e,x,y,z,w):
        b = self.b
        while j>=len(self.faces):
            self.faces.append(set())
        if col(j)[b.r]>=e or (j==0 and x>=e) or (j==1 and z>=e):
            return
        require(j>0)
        a,g = plane(b.n,j)
        opts = [(a,0,g)]
        if b.D==2 and b.l<1500 and j>=2:
            opts += bundle(b.n,j)
        for a,h,g in opts:
            if a*y+h*w+g*(e-1)<=b.F:
                self.faces[j].add((a,h,g))
                return
        raise ValueError((b.l,b.h,b.d,j,e,x,y,z,w))

    def emit(self, info, x,y,z,w):
        kind,i,j,es = info
        for t,e in enumerate(es):
            if e:
                self.force(t,e+self.loss[t],x,y,z,w)
        return f'(.{kind} {i} {j} {arr(es)})'

    def lookup(self,es):
        b = self.b
        for i,j,seq in direct[b.l,b.h,b.d]:
            if len(seq)<=len(es) and all(e<=max(f,0) for e,f in zip(seq,es)):
                return 'direct',i,j,seq
        return None

    def low(self,x,z,w):
        b = self.b
        es = extra(b,x,x,z,w,20) if b.d==2 else b.powers(x,x,40)
        info = self.lookup(es)
        if info:
            return self.emit(info,x,x,z,w)
        require(b.d==2 and z<w)
        mid=(z+w)//2
        return f'(.cutY {mid} {self.low(x,z,mid)} {self.low(x,mid+1,w)})'

    def span(self,x,y):
        b = self.b
        if self.data is None:
            if x!=y:
                return None
            z = max(0,b.powers(x,x,2)[1]) if b.d==2 else 0
            body = self.low(x,z,x) if z<=x else '.empty'
        else:
            active = [r for r in self.data if r[0]<=x and y<=r[1]]
            if not active:
                return None
            if len(active[0])==4:
                l,h,k,_ = active[0]
                es = b.powers(l,h,k)
                i,j = gaps[b.h,b.D,tuple(es)]
                return self.emit(('gap',i,j,es),x,y,0,y)
            z = max(0,b.powers(y,y,2)[1])
            start = z
            parts = []
            while start<=y:
                choices = [r for r in active if r[2]<=start<=r[3]]
                if not choices:
                    return None
                l,h,u,v,k,a = max(choices,key=lambda r:r[3])
                es = extra(b,l,h,u,v,k)
                if a:
                    i,j = gaps[b.h,b.D,tuple(es)]
                    info = 'gap',i,j,es
                else:
                    info = self.lookup(es)
                    require(info is not None)
                parts.append((info,start,min(v,y)))
                start = v+1
            body = '.empty'
            for info,u,v in reversed(parts):
                node = self.emit(info,x,y,u,v)
                body = node if v==y else f'(.cutY {v} {node} {body})'
        if z:
            self.force(1,z,x,y,0,y)
            body = f'(.raiseY {z} {body})'
        return f'(.cutX {y} {body} .empty)'

    def tree(self,x,y):
        if x>y:
            return '.empty'
        s = self.span(x,y)
        if s:
            return s
        require(x<y)
        ends = [r[1] for r in self.data or [] if x<=r[1]<y]
        mid=(x+y)//2
        a = min(ends,key=lambda k:abs(k-mid)) if ends else mid
        return f'(.cutX {a} {self.tree(x,a)} {self.tree(a+1,y)})'

    def entry(self):
        b = self.b
        tree = self.tree(b.low,b.high)
        cols = [tup(P[i],self.loss[i],arr(tup(*u) for u in sorted(faces)))
                for i,faces in enumerate(self.faces)]
        v = slope(b.n) if b.r<=b.n and b.low>t3[b.r] else 0
        box = tup(b.l,b.h,b.d,b.D,b.r,b.n,b.low,b.high,v,arr(cols))
        return tup(box,self.loss[0],tree)


def groups():
    for d in range(2,65):
        yield [Certificate(Box(l,l+4,d,d),None) for l in range(16,100 if d==2 else 64,4)]
    for name in ('boxes','pairs','d3','d4','d6','d9','d17','d33'):
        yield [Certificate(Box(l,h,d,D),data) for l,h,d,D,data in
               map(json.loads,(root/(name+'.jsonl')).read_text().splitlines())]


def combine(items, method):
    if len(items)==1:
        return items[0]
    mid = len(items)//2
    return f'(Band.{method} {combine(items[:mid],method)}\n    {combine(items[mid:],method)})'


def main():
    load()
    out.mkdir(exist_ok=True)
    imports = []
    for idx,cs in enumerate(groups()):
        imports.append(f'import CoverRows.S{idx}')
        txt = ['import CoverSound','-- Generated by multi/coverage.py.',
               'set_option maxRecDepth 32768','set_option maxHeartbeats 0',
               'set_option exponentiation.threshold 500000',
               'namespace DoubleFactorial.Odd.Cover']
        for j,c in enumerate(cs):
            e = c.entry()
            txt += [f'def r{idx}_{j} : Entry := {e}',
                    f'theorem ok{idx}_{j} : segment {c.b.d} {c.b.D} {c.b.h} {c.b.l} [r{idx}_{j}] = true := by decide +kernel']
        band = combine([f'(checked ok{idx}_{j})' for j in range(len(cs))], 'join')
        txt += [f'theorem band{idx} : Band {cs[0].b.d} {cs[0].b.D} {cs[0].b.l} {cs[-1].b.h} :=',
                '  '+band,'end DoubleFactorial.Odd.Cover','']
        (out/f'S{idx}.lean').write_text('\n'.join(txt),'utf8')
        print(idx,len(cs),sum(len(s) for s in txt),flush=True)

    lo = combine([f'band{i}' for i in range(1,63)],'extend')
    hi = combine([f'band{i}' for i in range(65,71)],'extend')
    body = f"""
-- Generated by multi/coverage.py. Only the pre-existing rows are used.
namespace DoubleFactorial.Odd
open Cover

private theorem pairsCovered : Band 2 2 16 313146 :=
  Band.join band0 (Band.join band63 band64)

private theorem longerCovered : Band 3 64 16 164402 :=
  Band.join {lo} {hi}

theorem tableCoverage : TableCoverage := by
  intro c d m xs lg two seven ht ch _w lw hw req
  have f : Input c d m xs := ⟨lg,two,seven,ht,ch,lw,hw,req⟩
  have l : 16≤c.log2 := (Nat.le_log2 (by omega)).mpr lg
  have top := ht.2.2.1
  by_cases p : d=2
  · rw [ite_eq_left p] at top
    exact pairsCovered f two (by omega) l top
  rw [ite_eq_right p] at top
  exact longerCovered f (by omega) ht.2.1 l top

theorem classificationOfEstimate (analytic : AnalyticEstimate) : Classification :=
  classify analytic tableCoverage

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.tableCoverage
"""
    (root.parent/'FullCoverage.lean').write_text('\n'.join(imports)+'\n'+body,'utf8')


if __name__=='__main__':
    main()
