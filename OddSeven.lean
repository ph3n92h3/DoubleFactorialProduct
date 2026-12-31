import OddSmooth
import OddSevenOrders

/-! The first possible missing prime in an exceptional product is larger than 11.
    No small-endpoint result, height inequality or sieve is imported. -/
namespace DoubleFactorial.Odd
open Orders

/-- Any 7 in the residual product occurs together with an entire copy of 7!!.
    The complementary product has support in {3,5}. -/
theorem stripSeven {b : Nat} {xs : List Nat} (ch : chain b xs) (miss : ¬11 ∣ value xs) :
    ∃ z r n : Nat, value xs = 105^z*r ∧ r ∣ 15^n := by
  induction xs generalizing b with
  | nil => exact ⟨0,1,0,rfl,Nat.dvd_refl _⟩
  | cons u us ih =>
    obtain ⟨hu,pu,_,tail⟩ := ch
    change ¬11 ∣ df u * value us at miss
    have small : u < 11 := by
      apply Nat.lt_of_not_ge
      intro ge
      exact miss (Nat.dvd_mul_right_of_dvd (element (by decide) pu ge) _)
    obtain ⟨z,r,n,eqn,div⟩ := ih tail (fun h => miss (Nat.dvd_mul_left_of_dvd h _))
    change ∃ a s k : Nat, df u * value us = 105^a*s ∧ s ∣ 15^k
    rw [eqn]
    by_cases h : 7 ≤ u
    · obtain ⟨v,hv⟩ := nested (by decide : 7%2=1) pu h
      have d := nested pu (by decide : 9%2=1) (by omega)
      rw [hv] at d
      change 105 * v ∣ 105 * 9 at d
      have dv := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<105) d
      refine ⟨z+1,v*r,n+2,?_,?_⟩
      · rw [hv, Nat.pow_succ]
        change 105*v*(105^z*r)=105^z*105*(v*r)
        ac_rfl
      · rw [Nat.pow_add,Nat.mul_comm _ (15^2)]
        exact Nat.mul_dvd_mul (Nat.dvd_trans dv (by decide)) div
    · refine ⟨z,df u*r,n+1,by ac_rfl,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm (15^n)]
      exact Nat.mul_dvd_mul (nested pu (by decide : 5%2=1) (by omega)) div

theorem sevenPowers {b : Nat} {xs : List Nat} (ch : chain b xs)
    (miss : ¬11 ∣ value xs) (has : 7 ∣ value xs) :
    ∃ x y z : Nat, 1 ≤ z ∧ z ≤ x ∧ z ≤ y ∧ value xs = 3^x * 5^y * 7^z := by
  obtain ⟨z,r,n,e,d⟩ := stripSeven ch miss
  have hz : 1 ≤ z := by
    by_cases h : z = 0
    · rw [e,h,Nat.pow_zero,Nat.one_mul] at has
      exact False.elim ((by decide : Nat.Coprime 7 15).pow_right n |>.eq_one_of_dvd
        (Nat.dvd_trans has d) |> (by decide : 7 ≠ 1))
    omega
  change r ∣ (3*5)^n at d
  rw [Nat.mul_pow] at d
  obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp d
  obtain ⟨i,rfl⟩ := divisorOfPower three ha
  obtain ⟨j,rfl⟩ := divisorOfPower five hb
  refine ⟨z+i,z+j,z,hz,by omega,by omega,?_⟩
  rw [e,Nat.pow_add,Nat.pow_add]
  change (3*5*7)^z * (3^i*5^j) = _
  rw [Nat.mul_pow,Nat.mul_pow]
  ac_rfl

private theorem middleSeven {u v n : Nat} (hu : 9 ≤ u) (hv : 9 ≤ v)
    (diff : u=v+4 ∨ v=u+4)
    (du : u ∣ 15^n) (dv : v ∣ 15^n) (d3 : 3 ∣ u) (d5 : 5 ∣ v) : False := by
  obtain ⟨x,rfl⟩ := pure three five rfl du (by omega)
  obtain ⟨y,rfl⟩ := pure five three rfl dv (by omega)
  have hx := parityPow (by decide : 1<5) (by decide : (3^2)^2%5=1) x
  rw [Nat.pow_right_comm,Nat.pow_mod] at hx
  have even : 2 ∣ x := by
    by_cases he : 2 ∣ x
    · exact he
    rw [ite_eq_right he] at hx
    rcases diff with h|h
    · rw [show 3^x%5=4 by omega] at hx; contradiction
    · rw [show 3^x%5=1 by omega] at hx; contradiction
  rcases diff with h|h
  · obtain ⟨k,rfl⟩ := even
    let t := 3^k
    rw [Nat.mul_comm 2 k,Nat.pow_mul,Nat.pow_two] at h
    change t*t=5^y+4 at h
    have gt : 3 < t := by
      apply Nat.lt_of_not_ge
      intro le
      have := Nat.mul_le_mul le le
      omega
    have eq : (t+2)*(t-2)=5^y := by rw [← Nat.mul_self_sub_mul_self_eq,h]; omega
    have aux : ∀ a, 1 < a → a ∣ 5^y → 5 ∣ a := by
      intro a big dvd
      rcases five.2 a with q|q
      · exact q
      have := (q.symm.pow_right y).eq_one_of_dvd dvd
      omega
    have a := aux (t+2) (by omega) ⟨_,eq.symm⟩
    have b := aux (t-2) (by omega) ⟨t+2,by rw [← eq,Nat.mul_comm]⟩
    omega
  · have hy : 2 ∣ y := by
      have hy := parityPow (by decide : 1<3) (by decide : 5^2%3=1) y
      by_cases e : 2 ∣ y
      · exact e
      rw [ite_eq_right e] at hy
      omega
    have a := multiple (by decide : 1<8) (by decide : 3^2%8=1) even
    have b := multiple (by decide : 1<8) (by decide : 5^2%8=1) hy
    omega

/-- No triple of consecutive odd terms greater than seven can have
    all its primes in {3,5,7}. -/
theorem noTriple {a n z : Nat} (ha : 9 ≤ a)
    (div : (a+4)*((a+2)*a) ∣ 15^n*7^z) : False := by
  have clear7 : ∀ t, t ∣ (a+4)*((a+2)*a) → ¬7 ∣ t → t ∣ 15^n := by
    intro t dt nt
    exact (((seven.2 t).resolve_left nt).symm.pow_right z).dvd_of_dvd_mul_right
      (Nat.dvd_trans dt div)
  have supp : ∀ t, t ∣ (a+4)*((a+2)*a) → 1 < t → 3 ∣ t ∨ 5 ∣ t ∨ 7 ∣ t := by
    intro t dt big
    by_cases h : 7 ∣ t
    · exact Or.inr (Or.inr h)
    exact (support big (clear7 _ dt h)).imp_right Or.inl
  have first : a ∣ (a+4)*((a+2)*a) :=
    Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _
  have last : a+4 ∣ (a+4)*((a+2)*a) := Nat.dvd_mul_right _ _
  have mid : 7 ∣ a+2 := by
    apply Classical.byContradiction
    intro miss
    by_cases h : 7 ∣ a
    · have pair : (a+4)*(a+2) ∣ 15^n := by
        apply clear7
        · exact ⟨a,by rw [Nat.mul_assoc]⟩
        · exact fun t => (show ¬7 ∣ a+4 by omega)
            ((((seven.2 (a+2)).resolve_left miss)).dvd_of_dvd_mul_right t)
      have := pairOfDivisors (c:=a+4) (by omega)
        (by rw [show a+4-2=a+2 by omega]; exact pair : (a+4)*(a+4-2) ∣ 15^n)
      omega
    · have pair : (a+2)*a ∣ 15^n := by
        apply clear7
        · exact Nat.dvd_mul_left _ _
        · exact fun t => h (((seven.2 (a+2)).resolve_left miss).dvd_of_dvd_mul_left t)
      have top := pairOfDivisors (c:=a+2) (n:=n) (by omega) (by simpa using pair)
      have := supp (a+4) last (by omega)
      omega
  have du := clear7 a first (by omega)
  have dv := clear7 (a+4) last (by omega)
  rcases support (by omega) du with p|p <;> rcases support (by omega) dv with q|q
  · omega
  · exact middleSeven ha (by omega) (by omega) du dv p q
  · exact middleSeven (by omega) ha (by omega) dv du q p
  · omega

private theorem separate {a b u v : Nat} (e : a*b=u*v) (h : a.Coprime v)
    (g : b.Coprime u) (hu : 0 < u) : a=u ∧ b=v := by
  have d : a ∣ u := h.dvd_of_dvd_mul_right ⟨b,e.symm⟩
  have f : u ∣ a := g.symm.dvd_of_dvd_mul_right ⟨v,e⟩
  have t := Nat.dvd_antisymm d f
  rw [t] at e
  exact ⟨t,Nat.eq_of_mul_eq_mul_left hu e⟩

private theorem splitPair {a b x y z : Nat} (ha : 1 < a)
    (diff : a=b+2 ∨ b=a+2) (hz : 1 ≤ z) (xz : z ≤ x) (yz : z ≤ y)
    (eqn : a*b=3^x*5^y*7^z) (sevenB : 7 ∣ b) : False := by
  have c7 := ((seven.2 a).resolve_left (by omega)).symm.pow_right z
  by_cases da : 3 ∣ a
  · have c3 := ((three.2 b).resolve_left (by omega)).symm.pow_right x
    by_cases fa : 5 ∣ a
    · have c5 := ((five.2 b).resolve_left (by omega)).symm.pow_right y
      obtain ⟨rfl,rfl⟩ := separate eqn c7 (c3.mul_right c5)
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
      have lower := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3) xz)
        (Nat.pow_le_pow_right (by decide : 0<5) yz)
      rw [← Nat.mul_pow] at lower
      cases z with
      | zero => omega
      | succ z =>
        rw [Nat.pow_succ] at lower
        have inc := Nat.pow_le_pow_left (by decide : 7 ≤ 3*5) z
        have pos := Nat.pow_pos (n:=z) (by decide : 0<7)
        rw [Nat.pow_succ 7] at diff
        omega
    · have c5 := ((five.2 a).resolve_left fa).symm.pow_right y
      rw [Nat.mul_assoc] at eqn
      obtain ⟨rfl,rfl⟩ := separate eqn (c5.mul_right c7) c3
        (Nat.pow_pos (by decide))
      exact noIsolatedThree hz yz diff
  · have c3 := ((three.2 a).resolve_left da).symm.pow_right x
    have fa : 5 ∣ a := by
      rcases five.2 a with d|c5
      · exact d
      have cp := (c3.mul_right (c5.symm.pow_right y)).mul_right c7
      have := cp.eq_one_of_dvd ⟨b,eqn.symm⟩
      omega
    have c5 := ((five.2 b).resolve_left (by omega)).symm.pow_right y
    rw [Nat.mul_comm (3^x),Nat.mul_assoc] at eqn
    obtain ⟨rfl,rfl⟩ := separate eqn (c3.mul_right c7) c5 (Nat.pow_pos (by decide))
    exact noIsolatedFive (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (show 1 ≤ x by omega)) _)
      sevenB diff

/-- Any non-recurrence solution outside the known example must have
    11 dividing its residual product. -/
theorem classifyAwayEleven {c b : Nat} {xs : List Nat} (miss : ¬11 ∣ value xs) :
    Solution c b xs ↔ c = 27 ∧ b = 23 ∧ xs = [5,5,3] := by
  by_cases has : 7 ∣ value xs
  · constructor
    · intro sol
      obtain ⟨d,_,_,pb,hd,_,ch,eqn⟩ := (cancel _ _ _).mp sol
      have hb : 7 ≤ b := by
        have := (forced ch (by decide : 5%2=1) (by decide) (by decide) has).1
        omega
      obtain ⟨x,y,z,hz,xz,yz,form⟩ := sevenPowers ch miss has
      have w := eqn.trans form
      have short : d=2 := by
        apply Nat.le_antisymm _ hd
        apply Nat.le_of_not_gt
        intro h
        have div : block b d ∣ 15^(x+y)*7^z := by
          rw [w]
          apply Nat.mul_dvd_mul _ (Nat.dvd_refl _)
          change 3^x*5^y ∣ (3*5)^(x+y)
          rw [Nat.mul_pow]
          exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))
        let a := b+2*(d-2)
        apply noTriple (a:=a) (n:=x+y) (z:=z) (by unfold a; omega)
        apply Nat.dvd_trans _ div
        conv => rhs; rw [show d=d-3+1+1+1 by omega,block,block,block]
        rw [show b+2*(d-3+1+1+1)=a+4 by unfold a; omega,
            show b+2*(d-3+1+1)=a+2 by unfold a; omega,
            show b+2*(d-3+1)=a by unfold a; omega]
        exact ⟨block b (d-3),by simp only [Nat.mul_assoc]⟩
      subst d
      change (b+4)*((b+2)*1) = _ at w
      rw [Nat.mul_one] at w
      rw [← eqn] at has
      change 7 ∣ (b+4)*((b+2)*1) at has
      rw [Nat.mul_one] at has
      exfalso
      rcases seven.2 (b+4) with p|co
      · exact splitPair (a:=b+2) (b:=b+4) (by omega) (by omega) hz xz yz
          (by rw [Nat.mul_comm]; exact w) p
      · exact splitPair (by omega) (by omega) hz xz yz w (co.dvd_of_dvd_mul_left has)
    · rintro ⟨rfl,rfl,rfl⟩
      exact example27
  · exact classifyAwaySeven has

/-- An equivalent index formulation. No endpoint or multiplicity restrictions. -/
theorem classifyNine {c b : Nat} {xs : List Nat} (ch : chain 9 xs) :
    Solution c b xs ↔ c = 27 ∧ b = 23 ∧ xs = [5,5,3] := by
  suffices co : Nat.Coprime 11 (value xs) from
    classifyAwayEleven (fun dvd => (by decide : 11 ≠ 1) (co.eq_one_of_dvd dvd))
  suffices h : ∀ {a ys}, a ≤ 9 → chain a ys → Nat.Coprime 11 (value ys) from h (by decide) ch
  intro a ys ha t
  induction ys generalizing a with
  | nil => exact Nat.coprime_one_right _
  | cons u us ih =>
    obtain ⟨_,pu,le,tail⟩ := t
    have cp : Nat.Coprime 11 (df 9) := by decide +kernel
    exact Nat.Coprime.mul_right (Nat.Coprime.coprime_dvd_right (nested pu (by decide) (by omega)) cp)
      (ih (by omega) tail)

end DoubleFactorial.Odd

#print axioms DoubleFactorial.Odd.classifyAwayEleven
#print axioms DoubleFactorial.Odd.classifyNine
