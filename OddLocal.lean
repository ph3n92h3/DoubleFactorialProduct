import OddMassSplit
import OddGrowth

namespace DoubleFactorial.Odd
open Rank Units Uniform

theorem neighboursDvd {b d i : Nat} (lo : 1≤i) (hi : i<d) :
    (b+2*i)*(b+2*i+2) ∣ block b d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [block]
    by_cases endpt : i=d
    · rw [endpt,show b+2*(d+1)=b+2*d+2 by omega,Nat.mul_comm (b+2*d)]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) (Four.term ⟨d,by omega,Nat.le_refl _,rfl⟩)
    exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

/-- For any fixed threshold and all sufficiently large m, one adjacent
    product has at least two distinct primes above the threshold to odd order.
    The ordered pair is chosen independently of the threshold. -/
theorem twoLargeAll {b d m : Nat} {xs : List Nat} (rep : Represents b d (m::xs)) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ L, constant d*(4^L)^7≤m → ∀ p,
      ∃ q e : Nat, q≠p ∧ L<q ∧ q≤m ∧ 1<q ∧ q%2=1 ∧ PrimeDivisor q ∧
        Exact q (2*e+1) ((b+2*i)*(b+2*i+2)) := by
  obtain ⟨i,lo,hi,key⟩ := excludeLinear rep
  refine ⟨i,lo,hi,?_⟩
  intro L high p
  obtain ⟨D,y,_,py,eq,free⟩ := squarePart ((b+2*i)*(b+2*i+2)) (Nat.mul_pos (by omega) (by omega))
  have md := classMod (by have := rep.2.1; omega : 2 ∣ b+2*i+1)
    (show UnitEq D (b+2*i+1) y by unfold UnitEq; grind)
  obtain ⟨u,v,_,t⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨u,v,Nat.le_refl _,t⟩
  have sub := neighboursDvd (b:=b) lo hi
  rw [rep.2.2.2.2.2] at sub
  obtain ⟨B,pb,lb,cover⟩ := primeCover L
  exact nextPrime ch (by omega) sub eq py md free pb
    (fun q pr l _ h => cover q pr l h)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ lb) (key D y _ eq high)) p

namespace Lucas

theorem localExact {b d i q : Nat} {ys : List Nat} (rep : Represents b d ys)
    (lo : 1≤i) (hi : i<d) (pr : PrimeDivisor q) (big : 1<q) (oq : q%2=1)
    (le : d≤q) (hit : q ∣ (b+2*i)*(b+2*i+2)) :
    Exact q (total q ys) ((b+2*i)*(b+2*i+2)) := by
  have sub := neighboursDvd (b:=b) lo hi
  rw [rep.2.2.2.2.2] at sub
  have vy := valueExact pr oq big rep.2.2.2.2.1
  have power : q^(total q ys) ∣ block b d := by
    rw [rep.2.2.2.2.2]
    exact (vy.iff big).mpr (Nat.le_refl _)
  have dv : q^(total q ys) ∣ (b+2*i)*(b+2*i+2) := by
    rcases pr.2 (b+2*i) with l|co
    · exact Nat.dvd_mul_right_of_dvd
        (transfer pr oq big le ⟨i,lo,by omega,rfl⟩ l power) _
    exact Nat.dvd_mul_left_of_dvd
      (transfer pr oq big le ⟨i+1,by omega,by omega,by omega⟩ (co.dvd_of_dvd_mul_left hit) power) _
  obtain ⟨e,ex⟩ := exactAt pr big ((b+2*i)*(b+2*i+2)) (Nat.mul_pos (by omega) (by omega))
  have same := Nat.le_antisymm ((ex.iff big).mp dv)
    ((vy.iff big).mp (Nat.dvd_trans ((ex.iff big).mpr (Nat.le_refl _)) sub))
  rw [same]; exact ex

/-- The odd-order mass test extends to any adjacent position. Only primes
    that cannot repeat elsewhere are counted towards the chosen divisor h. -/
theorem blockMass {b d i n u h : Nat} {ys : List Nat} (rep : Represents b d ys)
    (lo : 1≤i) (hi : i<d) (exp : Expansion (b+2*i+1) u n)
    (mass : OddMass h ys) (localDvd : h ∣ (b+2*i)*(b+2*i+2))
    (wide : ∀ q, PrimeDivisor q → 1<q → q ∣ h → d≤q)
    (large : (b+2*i)*(b+2*i+2)≤h^3) : n=1 := by
  have ob := rep.2.1
  have ow : (b+2*i)*(b+2*i+2)%2=1 := by
    rw [Nat.mul_mod,show (b+2*i)%2=1 by omega,show (b+2*i+2)%2=1 by omega]
  apply localFirst exp (by omega) (by grind) ow localDvd mass.2.1 large
  intro q qr big oq dv
  have := mass.2.2 q qr big oq dv
  refine ⟨total q ys/2,?_⟩
  rw [show 2*(total q ys/2)+1=total q ys by omega]
  exact localExact rep lo hi qr big oq (wide q qr big dv) (Nat.dvd_trans dv localDvd)

end Lucas
end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.twoLargeAll
#print axioms DoubleFactorial.Odd.Lucas.blockMass
