import OddPeriod
import OddShort
import OddFundamental

/-! Lower bounds for a moving coefficient. Unlike a fundamental-unit
    obstruction, these bounds apply to every index simultaneously. -/
namespace DoubleFactorial.Odd.Uniform
open Rank Units

private theorem eighth {x : Nat} (p : 0<x) :
    ∃ L : Nat, x≤L^8 ∧ L^8<256*x := by
  suffices ∀ t : Nat, x≤t^8 → ∃ L : Nat, x≤L^8 ∧ L^8<256*x by
    exact this x (by simpa using Nat.pow_le_pow_right p (by decide : 1≤8))
  intro t h
  induction t with
  | zero => rw [show (0:Nat)^8=0 by decide] at h; omega
  | succ t ih =>
    by_cases lo : x≤t^8
    · exact ih lo
    by_cases z : t=0
    · rw [z] at h; exact ⟨1,h,by omega⟩
    have hi := Nat.pow_le_pow_left (show t+1≤2*t by omega) 8
    rw [Nat.mul_pow] at hi
    exact ⟨t+1,h,by omega⟩

def factor (d : Nat) := if d=2 then 289 else 578

private theorem scaleLimit {m d L T : Nat} (pl : 2≤L)
    (cap : m≤6*T+1) (len : 65536≤m → 12*d≤m)
    (max : T≤limit (4*L^7) d) : m≤factor d*L^7 := by
  have big : 128≤L^7 := Nat.pow_le_pow_left pl 7
  unfold limit at max
  unfold factor
  split
  next e => rw [e] at max; omega
  next _ =>
    by_cases huge : 65536≤m
    · have := len huge
      omega
    omega

/-- The same pair works for all representatives of its square class, all
    prime powers in the full product and all choices of the scale L. -/
theorem scaleWitness {b d m : Nat} {xs : List Nat} (rep : Represents b d (m::xs)) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ D y L : Nat, (b+2*i)*(b+2*i+2)=D*(y*y) → 4*D≤L^8 →
      m≤factor d*L^7 ∧ total 3 (m::xs)≤limit (4*L^7) d ∧
      ∀ p k, PrimeDivisor p → p%2=1 → 1<p → p^k ∣ block b d →
        k*(p-1)≤6*limit (4*L^7) d := by
  obtain ⟨i,lo,hi,key⟩ := commonPair rep
  refine ⟨i,lo,hi,?_⟩
  intro D y L eq bound
  have ob := rep.2.1
  have unit : UnitEq D (b+2*i+1) y := by unfold UnitEq; grind
  have md := classMod (by omega) unit
  have pl : 2≤L := by
    apply Nat.le_of_not_gt
    intro low
    have := Nat.pow_le_pow_left (show L≤1 by omega) 8
    omega
  have py : 0<y := by
    apply Nat.pos_of_ne_zero
    intro z
    have := Nat.mul_pos (show 0<b+2*i by omega) (show 0<b+2*i+2 by omega)
    rw [z,Nat.zero_mul,Nat.mul_zero] at eq
    omega
  obtain ⟨s,t,pt,g,h⟩ := Cycle.denseUnit md bound
  have r := key (4*L^7) ⟨D,y,s,t,by omega,py,pt,eq,g,h⟩
  have cap : m≤6*total 3 (m::xs)+1 := by
    have := Mass.index rep.2.2.2.2.1.2.1
    rw [total]; omega
  exact ⟨scaleLimit pl cap (fun big => (shortBlock rep big).1) r.1,r⟩

def constant (d : Nat) := (factor d)^8 * 1024^7

theorem growthWitness {b d m : Nat} {xs : List Nat} (rep : Represents b d (m::xs)) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ D y : Nat, (b+2*i)*(b+2*i+2)=D*(y*y) →
      m^8<constant d*D^7 := by
  obtain ⟨i,lo,hi,key⟩ := scaleWitness rep
  refine ⟨i,lo,hi,?_⟩
  intro D y eq
  have pd : 0<D := by
    by_cases z : D=0
    · have := Nat.mul_pos (show 0<b+2*i by omega) (show 0<b+2*i+2 by omega)
      rw [z,Nat.zero_mul] at eq; omega
    omega
  obtain ⟨L,low,high⟩ := eighth (by omega : 0<4*D)
  have fit := (key D y L eq low).1
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left fit 8)
  unfold constant
  rw [Nat.mul_pow,Nat.pow_right_comm L,Nat.mul_assoc,← Nat.mul_pow]
  have fac : 0<factor d := by unfold factor; split <;> decide
  exact Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left (by omega : L^8<1024*D) (by decide)) (Nat.pow_pos fac)

/-- An explicit polynomial threshold instead of an exponential one. -/
theorem excludeLinear {b d m : Nat} {xs : List Nat} (rep : Represents b d (m::xs)) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ D y A : Nat, (b+2*i)*(b+2*i+2)=D*(y*y) →
      constant d*A^7≤m → A*m<D := by
  obtain ⟨i,lo,hi,key⟩ := growthWitness rep
  refine ⟨i,lo,hi,?_⟩
  intro D y A eq high
  apply Nat.lt_of_not_ge
  intro few
  have h := Nat.lt_of_lt_of_le (key D y eq) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left few 7))
  rw [Nat.mul_pow,← Nat.mul_assoc,show m^8=m*m^7 from Nat.pow_succ'] at h
  exact Nat.not_le_of_lt h (Nat.mul_le_mul_right _ high)

theorem growthPair {b m D y : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (eq : value (m::xs)=D*(y*y)) :
    m^8<289^8*1024^7*D^7 := by
  obtain ⟨i,lo,hi,key⟩ := growthWitness rep
  rw [show i=1 by omega] at key
  have prod : (b+2)*(b+4)=value (m::xs) := by have := pairSquare rep; grind
  exact key D y (prod.trans eq)

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.growthWitness
#print axioms DoubleFactorial.Odd.Uniform.growthPair
#print axioms DoubleFactorial.Odd.Uniform.excludeLinear
