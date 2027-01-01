import OddFiveGap

/-! Nine simultaneous congruence obstructions for blocks of length at least three. -/
namespace DoubleFactorial.Odd.Five

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

def g60 : Identity := ⟨13,15,60,120519,[(5,4,0,22),
    (7,5,161,0),
    (11,5,2181,0),
    (13,5,0,2824)]⟩
theorem check60 : g60.fits 7=true := by decide +kernel

def g80 : Identity := ⟨13,25,80,211075,[(5,5,75,0),
    (7,5,0,73),
    (11,5,318,0),
    (13,5,0,4788)]⟩
theorem check80 : g80.fits 5=true := by decide +kernel

def g98 : Identity := ⟨13,34,98,19503,[(5,5,11,0),
    (7,5,0,267),
    (11,5,1771,0),
    (13,5,0,479)]⟩
theorem check98 : g98.fits 5=true := by decide +kernel

def g96 : Identity := ⟨17,20,96,535175,[(5,9,22100,0),
    (7,5,0,162),
    (11,5,1383,0),
    (13,5,0,11581),
    (17,5,9806,0)]⟩
theorem check96 : g96.fits 7=true := by decide +kernel

def g122 : Identity := ⟨17,36,122,1088831,[(5,9,7432,0),
    (7,5,265,0),
    (11,5,0,1106),
    (13,5,1645,0),
    (17,5,31022,0)]⟩
theorem check122 : g122.fits 7=true := by decide +kernel

def g140 : Identity := ⟨23,25,140,621512378615,[(5,9,0,7620),
    (7,9,43875,0),
    (11,5,0,324),
    (13,5,0,942),
    (17,5,0,8964),
    (19,5,11702,0),
    (23,5,60688,0)]⟩
theorem check140 : g140.fits 8=true := by decide +kernel

def g203 : Identity := ⟨29,40,203,258314561642021,[(5,19,79248947214,0),
    (7,9,0,127030),
    (11,5,57,0),
    (13,5,0,61),
    (17,5,9098,0),
    (19,5,1358,0),
    (23,5,0,2348),
    (29,5,47667,0)]⟩
theorem check203 : g203.fits 8=true := by decide +kernel

def g389 : Identity := ⟨53,65,389,558572587302792021638555598118427333,[(5,29,71509916581619202,0),
    (7,24,12576820232321469,0),
    (11,10,0,9897408),
    (13,10,45678014,0),
    (17,10,0,155233851),
    (19,5,0,1732),
    (23,5,1865,0),
    (29,5,3364,0),
    (31,5,0,3861),
    (37,5,8517,0),
    (41,5,0,8589),
    (43,5,4852,0)]⟩
theorem check389 : g389.fits 10=true := by decide +kernel

def g911 : Identity := ⟨127,155,911,73053008191760036082881,[(5,79,0,15176871016024347191953421255591619626024482663497999),
    (7,47,0,1326139821541273359123487530770324079),
    (11,33,0,1207060355391055578255832849488),
    (13,23,0,410594828334271311775),
    (17,19,35786389653383289592,0),
    (19,14,0,316352999138169),
    (23,14,3969886036260814,0),
    (29,10,109093062124,0)]⟩
theorem check911 : g911.fits 27=true := by decide +kernel

end DoubleFactorial.Odd.Five
#print axioms DoubleFactorial.Odd.Five.Identity.excludeBlock
#print axioms DoubleFactorial.Odd.Five.check911
