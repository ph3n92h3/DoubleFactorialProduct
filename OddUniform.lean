import OddDescent
import OddMass

/-! A uniform Pell obstruction. No restriction on the prime support of W. -/
namespace DoubleFactorial.Odd
open Rank Units

/-- The square class of w admits a positive Pell solution of height at most 3^h.
    The exhibited solution need not be fundamental. -/
def SmallClass (w h : Nat) : Prop :=
  ∃ D y s t : Nat, 0<D ∧ 0<y ∧ 0<t ∧ w=D*(y*y) ∧ UnitEq D s t ∧ s≤3^h

namespace Uniform

private theorem estimate {x w h T k : Nat} (ev : 2 ∣ x) (eq : x*x=w+1)
    (size : x≤2^(9*T^2)) (sc : SmallClass w h) (d : 3^k ∣ w) :
    1≤h ∧ 3^k ≤ 1296*(3^h)^6*T^4 := by
  obtain ⟨D,y,s,t,p,q,r,g,j,l⟩ := sc
  obtain ⟨u,v,hu,_,normU,_,le,minU⟩ := leastUnit p j r
  have uh := Nat.le_trans le l
  have hh : 1≤h := by
    cases h with
    | zero => rw [Nat.pow_zero] at uh; omega
    | succ => omega
  rw [g] at eq d
  obtain ⟨n,ex,ey⟩ := generate normU (show UnitEq D x y from eq) hu minU
  have hn : 0<n := by
    by_cases z : n=0
    · rw [z] at ey
      change y=0 at ey
      omega
    omega
  rw [ey] at d
  rw [ex] at ev size
  have b := valuationBound normU hu hn ev d
  have nle := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    (Nat.le_trans (Nat.pow_le_pow_left (show 2≤u by omega) n) (Nat.le_trans (growth n) size))
  refine ⟨hh,Nat.le_trans b ?_⟩
  have up := Nat.mul_le_mul (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left uh 6))
    (Nat.pow_le_pow_left nle 2)
  rw [Nat.mul_pow 9,← Nat.pow_mul T] at up
  apply Nat.le_trans up
  apply Nat.le_of_eq
  rw [show 1296=16*9^2 by decide]
  change 16*(3^h)^6*(9^2*T^4)=_
  ac_rfl

/-- A single adjacent pair carries all but the factorial loss of the 3-order. -/
theorem adjacent {b d : Nat} {xs : List Nat} (rep : Represents b d xs) :
    ∃ i, 1≤i ∧ i<d ∧
      3^(total 3 xs-(d-1)/2) ∣ (b+2*i)*(b+2*i+2) := by
  have hd := rep.2.2.1
  have eqn := rep.2.2.2.2.2
  have ch := rep.2.2.2.2.1
  let T := total 3 xs
  obtain ⟨f,lf,hf⟩ := Mass.factBound (d-1)
  by_cases few : T ≤ (d-1)/2
  · refine ⟨1,by omega,by omega,?_⟩
    rw [Nat.sub_eq_zero_of_le few,Nat.pow_zero]
    exact Nat.one_dvd _
  have req : Required (block b d) d (3^(T-(d-1)/2)) := by
    refine ⟨3,f,_,Orders.three,by decide,rfl,?_,?_⟩
    · rw [eqn]
      apply ((valueExact Orders.three (by decide) (by decide) ch).iff (by decide)).mpr
      change f+(T-(d-1)/2) ≤ T
      omega
    · exact fun h => Nat.not_succ_le_self f ((hf.iff (by decide)).mp h)
  obtain ⟨r,hr,e⟩ := slot (by omega) (Nat.le_refl _) req
  rw [show ((b+2*d : Nat) : Int)-2*(r : Int)=↑(b+2*(d-r) : Nat) by omega] at e
  have p := Int.ofNat_dvd.mp e
  by_cases lt : d-r<d
  · exact ⟨d-r,by omega,lt,Nat.dvd_mul_right_of_dvd p _⟩
  · refine ⟨d-1,by omega,by omega, Nat.dvd_mul_left_of_dvd ?_ _⟩
    rw [show b+2*(d-1)+2=b+2*(d-r) by omega]
    exact p

def limit (h d : Nat) := 12*h + 2*((d-1)/2) + 14

/-- All odd prime powers are constrained by the same pair of neighbours. -/
theorem commonPair {b d : Nat} {xs : List Nat} (rep : Represents b d xs) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ h, SmallClass ((b+2*i)*(b+2*i+2)) h →
      total 3 xs ≤ limit h d ∧
      (∀ p k, PrimeDivisor p → p%2=1 → 1<p → p^k ∣ block b d → k*(p-1) ≤ 6*limit h d) := by
  obtain ⟨i,lo,hi,dv⟩ := adjacent rep
  have ob := rep.2.1
  have ch := rep.2.2.2.2.1
  have eqn := rep.2.2.2.2.2
  refine ⟨i,lo,hi,?_⟩
  intro h sc
  let a := b+2*i
  have eq : (a+1)*(a+1)=a*(a+2)+1 := by grind
  have large : a+1≤2^(9*(total 3 xs)^2) := by
    have sub : a+2 ∣ block b d := Four.term ⟨i+1,by omega,by omega,rfl⟩
    have l := Nat.le_of_dvd (blockPos _ _) sub
    rw [eqn] at l
    exact Nat.le_trans (by omega) (Nat.le_trans l (Mass.height ch))
  obtain ⟨hh,bd⟩ := estimate (by unfold a; omega) eq large sc dv
  have upper := Mass.absorb (Nat.le_refl _) hh bd
  refine ⟨upper,?_⟩
  intro p k hp o big dvd
  rw [eqn] at dvd
  exact Nat.le_trans (Mass.contribution ch hp o big dvd) (Nat.mul_le_mul_left 6 upper)

/-- For any fixed square class and any number of factors, an explicit size
    bound for the pair case. No smoothness threshold or analytic assumptions. -/
theorem pairBound {b h : Nat} {xs : List Nat} (rep : Represents b 2 xs)
    (sc : SmallClass (value xs) h) :
    total 3 xs ≤ 12*h+14 ∧ value xs ≤ (6*(12*h+14)+1)^(3*(12*h+14)) := by
  obtain ⟨i,lo,hi,p⟩ := commonPair rep
  have g : (b+2*i)*(b+2*i+2)=value xs := by
    rw [show i=1 by omega,← rep.2.2.2.2.2,Nat.mul_comm]
    change (b+4)*(b+2)=(b+4)*((b+2)*1)
    rw [Nat.mul_one]
  rw [g] at p
  have u : total 3 xs ≤ 12*h+14 := (p h sc).1
  refine ⟨u,Nat.le_trans (Mass.ceiling rep.2.2.2.2.1) ?_⟩
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_right (by omega) (by omega))

end Uniform
end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.Uniform.commonPair
#print axioms DoubleFactorial.Odd.Uniform.pairBound
