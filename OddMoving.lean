import OddFundamental

/-! Moving square classes, both for a single pair and inside longer blocks. -/
namespace DoubleFactorial.Odd.Uniform
open Units Rank

theorem nextPrime {w D y m B L : Nat} {ys : List Nat}
    (ch : chain m ys) (hm : 1≤m) (sub : w ∣ value ys)
    (eq : w=D*(y*y)) (py : 0<y) (md : D%4=3) (free : ∀ a, 1<a → ¬a*a ∣ D)
    (pb : 0<B) (cover : ∀ q, PrimeDivisor q → 1<q → q%2=1 → q≤L → q ∣ B)
    (l : B*m<D) (p : Nat) :
    ∃ q e : Nat, q≠p ∧ L<q ∧ q≤m ∧ 1<q ∧ q%2=1 ∧ PrimeDivisor q ∧
      Exact q (2*e+1) w := by
  let P := if 0<p ∧ p≤m then p else 1
  have bound : 0<P ∧ P≤m := by unfold P; split <;> omega
  apply Classical.byContradiction
  intro bad
  have dv : D ∣ B*P := by
    apply dividesOfOrders (by omega)
    intro q hq prime odd
    rcases prime.2 D with ⟨r,h⟩|co
    · have cop := (prime.2 r).resolve_left fun z =>
        free q hq (by rw [h]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) z)
      have ex : Exact q 1 D := ⟨r,by rw [Nat.pow_one,h],cop⟩
      have cap := primeCap prime hq odd ch
        (Nat.dvd_trans (by rw [eq,h]; exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _) sub)
      refine ⟨1,ex,?_⟩
      rw [Nat.pow_one]
      by_cases a : q≤L
      · exact Nat.dvd_mul_right_of_dvd (cover q prime hq odd a) _
      by_cases z : q=p
      · have pe : P=q := by unfold P; split <;> omega
        rw [pe]
        exact Nat.dvd_mul_left _ _
      obtain ⟨i,hy⟩ := exactAt prime hq y py
      apply False.elim
      apply bad
      refine ⟨q,i,z,by omega,cap,hq,odd,prime,?_⟩
      rw [eq,← Nat.pow_two,Nat.add_comm (2*i)]
      exact ex.mul (hy.pow 2)
    exact ⟨0,⟨D,by simp,co⟩,by simp⟩
  exact Nat.not_le_of_lt l (Nat.le_trans (Nat.le_of_dvd (Nat.mul_pos pb bound.1) dv)
    (Nat.mul_le_mul_left _ bound.2))

/-- No distinguished large prime can account for the entire large-prime
    support of the squarefree kernel. The excluded p can be chosen afterwards. -/
theorem twoLarge {b m D L : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (one : FundamentalAt D (b+3)) (free : ∀ a : Nat, 1<a → ¬a*a ∣ D)
    (big : 2*3^(16*df (2*L+1))≤m) (p : Nat) :
    ∃ q e : Nat, q≠p ∧ L<q ∧ q≤m ∧ 1<q ∧ q%2=1 ∧ PrimeDivisor q ∧
      Exact q (2*e+1) (value (m::xs)) := by
  have l := superlinear rep one big
  obtain ⟨y,py,g,_⟩ := one
  have md := classMod (by have := rep.2.1; omega) g
  unfold UnitEq at g
  rw [pairSquare rep] at g
  have eq := Nat.add_right_cancel g
  obtain ⟨u,v,_,t⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨u,v,Nat.le_refl _,t⟩
  exact nextPrime ch (by omega) (Nat.dvd_refl _) eq py md free (pos (2*L+1))
    (fun _ _ _ odd _ => element odd (by omega) (by omega)) l p

private theorem blockCeiling {b d M : Nat} (le : b+2*d≤M) : block b d≤M^d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [block,Nat.pow_succ,Nat.mul_comm _ M]
    exact Nat.mul_le_mul le (ih (by omega))

theorem blockSlope {b d m D A i : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (lo : 1≤i) (hi : i<d) (height : b+2*i+1≤3^(2*D)) (pd : 1≤D)
    (big : 2*3^(16*(A+1)*A)≤m) : A*m<d*D := by
  have mb := rep.2.2.2.2.1.2.2.1
  apply Nat.lt_of_not_ge
  intro bad
  have dl := Nat.le_trans (Nat.le_mul_of_pos_right d pd) bad
  have mp : m≤3^(2*D) := by omega
  have pow : 1+2*A≤3^(2*A) := by
    suffices ∀ n : Nat, 1+n≤3^n from this _
    intro n
    induction n with
    | zero => decide
    | succ n ih => rw [Nat.pow_succ]; omega
  have endpoint : b+2*d ≤ 3^(2*A+2*D) := by
    rw [Nat.pow_add]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ pow)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    have := Nat.mul_le_mul_left A mp
    omega
  have cap := blockCeiling endpoint
  rw [rep.2.2.2.2.2,← Nat.pow_mul] at cap
  let k := (m+3)/4
  have low := tailLower (a:=16*(A+1)*A) (m:=m) (k:=k) (by unfold k; omega)
  have mid : df m≤value (m::xs) := Nat.le_mul_of_pos_right _ (positive xs)
  have h := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
    (Nat.le_trans low (Nat.le_trans mid cap))
  have e := Nat.mul_le_mul_left (4*(A+1)*A) (show m≤4*k by unfold k; omega)
  have f := Nat.mul_le_mul_left (2*(A+1)) bad
  have g := Nat.mul_le_mul_left (2*A) (Nat.le_mul_of_pos_right d pd)
  have pos := Nat.mul_pos (show 0<d by omega) pd
  grind

/-- A first power at *any* adjacent position, for arbitrary block lengths.
    The parameter A need not be fixed before choosing the representation. -/
theorem movingAll {b d m D A i : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (lo : 1≤i) (hi : i<d) (one : FundamentalAt D (b+2*i+1))
    (big : 2*3^(16*(A+1)*A)≤m) : A*m<d*D := by
  have ob := rep.2.1
  have height := fundamentalHeight (by omega) one
  have pd : 1≤D := by
    obtain ⟨_,_,g,_⟩ := one
    have := classMod (by omega) g
    omega
  exact blockSlope rep lo hi height pd big

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.twoLarge
#print axioms DoubleFactorial.Odd.Uniform.movingAll
