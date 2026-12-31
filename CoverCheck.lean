import CoverPlane
import OddFloors
import GapLedger
import DirectLedger

namespace DoubleFactorial.Odd.Cover

structure Region where
  x : Nat
  y : Nat
  z : Nat
  w : Nat

structure Basis where
  p : Nat
  k : Nat
  faces : List Plane

structure Box where
  l : Nat
  h : Nat
  d : Nat
  D : Nat
  r : Nat
  n : Nat
  low : Nat
  high : Nat
  slope : Nat
  cols : List Basis

def Box.F (b : Box) := 256*b.d*(b.l-1)

def primeTest (p : Nat) :=
  Nat.ble 3 p && Nat.beq (p%2) 1 && Nat.ble p 624 &&
    Nat.beq (Nat.gcd p (fact (min (p-1) 24))) 1

def loss (p k D : Nat) := !(Nat.beq (fact (D-1) % (p^(k+1))) 0)

def Basis.good (v : Basis) (b : Box) :=
  primeTest v.p && loss v.p v.k b.D && v.faces.all (fun u => u.check v.p 16 1 b.n)

def Basis.forces (v : Basis) (b : Box) (t : Region) (e : Nat) :=
  Nat.ble e (V v.p b.r) ||
  (Nat.beq v.p 3 && Nat.ble e t.x) ||
  (Nat.beq v.p 5 && Nat.ble e t.z) ||
  v.faces.any (fun u => Nat.ble (u.cost t.y t.w (e-1)) b.F)

/-- A zero in the exponent list skips an unused prime. -/
def supplies (b : Box) (t : Region) : List Basis → List Nat → List Nat → Bool
  | _, [], qs => qs.isEmpty
  | [], _::_, _ => false
  | v::vs, e::es, qs =>
    bif Nat.beq e 0 then supplies b t vs es qs
    else match qs with
    | [] => false
    | q::tail => Nat.beq (v.p^e) q && v.forces b t (v.k+e) && supplies b t vs es tail

def useRow {α : Type} (rows : List (List α)) (i j : Nat) (f : α → Bool) : Bool :=
  match rows[i]? with
  | none => false
  | some rs =>
    match rs[j]? with
    | none => false
    | some v => f v

inductive Tree where
  | cutX (a : Nat) (s t : Tree)
  | cutY (a : Nat) (s t : Tree)
  | raiseY (a : Nat) (s : Tree)
  | empty
  | gap (i j : Nat) (es : List Nat)
  | direct (i j : Nat) (es : List Nat)

def checkTree (b : Box) : Tree → Region → Bool
  | .cutX a s u, t =>
    checkTree b s ⟨t.x,a,t.z,min t.w a⟩ && checkTree b u ⟨a+1,t.y,t.z,t.w⟩
  | .cutY a s u, t =>
    checkTree b s ⟨t.x,t.y,t.z,a⟩ && checkTree b u ⟨t.x,t.y,a+1,t.w⟩
  | .raiseY a s, t =>
    b.cols.any (fun v => Nat.beq v.p 5 && v.forces b t a) &&
    checkTree b s ⟨t.x,t.y,a,t.w⟩
  | .empty, t => Nat.ble (t.y+1) t.x || Nat.ble (t.w+1) t.z
  | .gap i j es, t =>
    useRow OddGap.ledger i j fun row =>
      Nat.ble b.D row.D && Nat.ble row.D 64 && Nat.ble b.h row.H &&
        supplies b t b.cols es (row.q :: row.terms.map Prod.fst)
  | .direct i j es, t =>
    useRow directLedger i j fun row =>
      Nat.beq b.d row.d && Nat.beq b.D row.d &&
      Nat.ble row.lo (2^b.l) && Nat.ble (2^b.h) row.hi &&
        supplies b t b.cols es (row.steps.map Prod.fst)

def Box.indexOK (b : Box) :=
  Nat.ble b.n 49999 &&
  (Nat.beq b.n 49999 || Nat.ble (256*(b.h*b.D)+(b.n+1)) (S (b.n+1))) &&
  (Nat.ble b.r 3 ||
    ((Nat.beq b.D 2 || Nat.ble 3 b.d) &&
      (bif Nat.beq b.D 2 then pairFloors else tripleFloors).any
        (fun a => Nat.ble a.1 b.l && Nat.ble (2*b.r+1) a.2)))

def Box.lowOK (b : Box) :=
  Nat.ble b.low (V 3 b.r) ||
    (Nat.ble (b.slope*(b.low-1)) b.F && Plane.check ⟨b.slope,0,0⟩ 3 16 1 b.n)

def Box.highOK (b : Box) (k : Nat) :=
  loss 3 k b.D && Nat.ble (2^b.h) (3^(b.high+1-k))

def Box.valid (b : Box) (k : Nat) (tree : Tree) :=
  b.indexOK && (Nat.ble (b.n+1) b.r ||
    (b.lowOK && b.highOK k && b.cols.all (fun v => v.good b) &&
    checkTree b tree ⟨b.low,b.high,0,b.high⟩))

abbrev Entry := Box × Nat × Tree

def segment (d D stop : Nat) : Nat → List Entry → Bool
  | l, [] => Nat.beq l stop
  | l, (b,k,t)::xs =>
    Nat.beq b.d d && Nat.beq b.D D && Nat.beq b.l l && b.valid k t &&
      segment d D stop b.h xs

def Certified (d D l h : Nat) : Prop :=
  ∃ entries : List Entry, segment d D h l entries = true

end DoubleFactorial.Odd.Cover
