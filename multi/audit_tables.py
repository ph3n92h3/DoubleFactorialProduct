"""External coverage audit of the actual Lean rows. No lattice generator.

The kernel proves each entry valid. Here we read back only the fields
needed by GapApplies and DirectApplies. The valuation majorants, computed
in bounds.py and planes.py, are the mathematical input to this audit.
"""
from ast import literal_eval
from collections import defaultdict
import re
import check
from bounds import Box, P, require, lo_pair, lo_all
from planes import extra

base=check.root.parent
gaps=set()
direct=defaultdict(list)

def source(path):
    return (base/path).read_text(encoding='utf8')

def read_rows(kind,prefix):
    ledger=source(kind+'Ledger.lean').split(' := [',1)[1].split(']',1)[0]
    names=set(re.findall(prefix+r'\d+_\d+',ledger))
    seen=set()
    for path in (base/(kind+'Rows')).glob('S*.lean'):
        for line in source(path).splitlines():
            if line.startswith('def '):
                name=line.split()[1]
                require(name in names and name not in seen)
                seen.add(name)
            if line.startswith('⟨'):
                require(name in names)
                yield line[1:line.index('⟩')]
    require(names==seen)

def load():
    count=0
    for row in read_rows('Gap','part'):
        h,D,rest=row.split(',',2)
        powers=tuple((int(p),int(e)) for p,e in re.findall(r'Nat.pow (\d+) (\d+)',rest))
        require(len(powers)==rest.count('(')+1 and len(powers)>0)
        gaps.add((int(h),int(D),powers))
        count+=1
    require(count==3079)
    count=0
    for row in read_rows('Direct','direct'):
        l,h,d,seq=literal_eval(row)
        require(l==1<<(l.bit_length()-1) and h==1<<(h.bit_length()-1))
        direct[l.bit_length()-1,h.bit_length()-1,d].append(
            frozenset(q for q,a in seq))
        count+=1
    require(count==1735)
    print('Read 3079 gap rows and 1735 direct rows.',flush=True)

def gap(box,exps,a):
    require((box.h,box.D,tuple(zip(P,exps))) in gaps)

def available(box,exps):
    # A lower required power suffices. Include all smaller positive powers.
    choices=direct[box.l,box.h,box.d]
    require(box.d==box.D and choices)
    moduli={p**i for p,e in zip(P,exps) for i in range(1,e+1)}
    return any(qs<=moduli for qs in choices)

def lookup(box,exps):
    require(available(box,exps))

def main():
    load()
    require(len(lo_pair)==313146 and (len(lo_all)+3)//2==164402)
    floors=source('OddFloors.lean').split(' := [')[1:]
    require(len(floors)==2)
    floors=[literal_eval('['+s.split(']',1)[0]+']') for s in floors]
    def lower(b):
        require(any(l<=b.l and 2*b.r+1<=m for l,m in floors[0 if b.D==2 else 1]))

    for d in range(2,65):
        for l in range(16,100 if d==2 else 64,4):
            box=Box(l,l+4,d,d)
            lower(box)
            for x in range(box.low,box.high+1):
                if d>2:
                    lookup(box,box.powers(x,x,40))
                else:
                    # Test every admissible T5 separately, independent of
                    # the partition heuristic in direct.py.
                    for z in range(max(0,box.powers(x,x,2)[1]),x+1):
                        lookup(box,extra(box,x,x,z,z,20))
    print('Low bands covered by direct rows.',flush=True)
    original=check.band
    def audit(l,h,d,D,rows):
        lower(Box(l,h,d,D))
        original(l,h,d,D,rows)
    check.band=audit
    check.gap=gap
    check.direct=lookup
    check.file('boxes.jsonl',100,1500,2,2)
    check.file('pairs.jsonl',1500,len(lo_pair),2,2)
    start=3
    for D in [3,5,8,16,32,64]:
        check.file('d%d.jsonl'%start,64,(len(lo_all)+3)//2,start,D)
        start=D+1
    print('All integer bands covered by the Lean tables.')

if __name__=='__main__':main()
