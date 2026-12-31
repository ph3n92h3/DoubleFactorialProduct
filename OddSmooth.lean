import OddSmall
import OddSlots
import DirectData

namespace DoubleFactorial.Odd

private theorem three : PrimeDivisor 3 := by
  refine ⟨by decide,fun x => ?_⟩
  by_cases h : x%3 = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
  right
  change Nat.gcd 3 x = 1
  rw [Nat.gcd_rec]
  rcases (show x%3 = 1 ∨ x%3 = 2 by omega) with e | e <;> rw [e] <;> decide

private theorem five : PrimeDivisor 5 := by
  refine ⟨by decide,fun x => ?_⟩
  by_cases h : x%5 = 0
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
  right
  change Nat.gcd 5 x = 1
  rw [Nat.gcd_rec]
  rcases (show x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 ∨ x%5 = 4 by omega) with
    e | e | e | e <;> rw [e] <;> decide

private theorem divisorOfPower {x p n : Nat} (hp : PrimeDivisor p)
    (hd : x ∣ p^n) : ∃ i : Nat, x = p^i := by
  induction n generalizing x with
  | zero => exact ⟨0,Nat.dvd_one.mp hd⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at hd
    rcases hp.2 x with ⟨z,rfl⟩ | co
    · obtain ⟨i,rfl⟩ := ih (Nat.dvd_of_mul_dvd_mul_left hp.1 hd)
      exact ⟨i+1, by rw [Nat.pow_succ,Nat.mul_comm]⟩
    · exact ih (co.symm.dvd_of_dvd_mul_left hd)

private theorem smooth {xs : List Nat} (ch : chain 5 xs) : value xs ∣ 15^xs.length := by
  suffices ∀ {b : Nat} {ys : List Nat}, b ≤ 5 → chain b ys → value ys ∣ 15^ys.length from
    this (Nat.le_refl _) ch
  intro b ys hb h
  induction ys generalizing b with
  | nil => exact Nat.dvd_refl _
  | cons y ys ih =>
    obtain ⟨hy,py,yb,t⟩ := h
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_dvd_mul (nested py (by decide : 5%2=1) (by omega)) (ih (by omega) t)

private theorem support {x n : Nat} (big : 1 < x) (h : x ∣ 15^n) : 3 ∣ x ∨ 5 ∣ x := by
  rcases three.2 x with d|p
  · exact Or.inl d
  rcases five.2 x with d|q
  · exact Or.inr d
  have r : x.Coprime 15 := p.symm.mul_right q.symm
  have := (r.pow_right n).eq_one_of_dvd h
  omega

private theorem pure {x n p q : Nat} (hp : PrimeDivisor p) (hq : PrimeDivisor q)
    (e : p*q=15) (h : x ∣ 15^n) (no : ¬ q ∣ x) : ∃ i : Nat, x = p^i := by
  rw [← e, Nat.mul_pow] at h
  have co := (hq.2 x).resolve_left no
  exact divisorOfPower hp ((co.symm.pow_right _).dvd_of_dvd_mul_right h)

private def modulus := 9*125*7*11*13*101

private theorem periodic (p r n : Nat) (h : p^(r+300)%modulus = p^r%modulus)
    (hr : r ≤ n) : ∃ i, i < 300 ∧ p^n%modulus = p^(r+i)%modulus := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lt : n < r+300
    · exact ⟨n-r,by omega,by rw [Nat.add_sub_of_le hr]⟩
    obtain ⟨i,hi,eqn⟩ := ih (n-300) (by omega) (by omega)
    refine ⟨i,hi,Eq.trans ?_ eqn⟩
    have aux (k : Nat) : p^(r+300+k)%modulus = p^(r+k)%modulus := by
      rw [Nat.pow_add p (r+300),Nat.pow_add p r k,Nat.mul_mod,h,← Nat.mul_mod]
    have a := aux (n-(r+300))
    rw [show r+300+(n-(r+300))=n by omega, show r+(n-(r+300))=n-300 by omega] at a
    exact a

private def testPowers : Bool :=
  allBelow (fun i =>
    let a := 3^(2+i)
    (!(Nat.beq (a%125) 2) && !(Nat.beq (a%125) 123)) ||
    allBelow (fun j =>
      let b := 5^(3+j)
      !(Nat.beq (a%modulus) ((b+2)%modulus)) &&
      !(Nat.beq (b%modulus) ((a+2)%modulus))) 300) 300

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked : testPowers = true := by decide +kernel

private theorem take {f : Nat → Bool} {n i : Nat}
    (h : allBelow f n = true) (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at h
    by_cases e : i = n
    · exact e.symm ▸ h.1
    · exact ih h.2 (by omega)

theorem noLargePowers {x y : Nat} (hx : 2 ≤ x) (hy : 3 ≤ y)
    (diff : 3^x = 5^y+2 ∨ 5^y = 3^x+2) : False := by
  obtain ⟨i,hi,ha⟩ := periodic 3 2 x (by decide +kernel) hx
  obtain ⟨j,hj,hb⟩ := periodic 5 3 y (by decide +kernel) hy
  have zero : 5^y % 125 = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 5 hy)
  have ra : 3^x%125 = 3^(2+i)%125 := by
    have dv : 125 ∣ modulus := by decide
    rw [← Nat.mod_mod_of_dvd _ dv, ha, Nat.mod_mod_of_dvd _ dv]
  have first : 3^(2+i)%125 = 2 ∨ 3^(2+i)%125 = 123 := by
    rw [← ra]
    omega
  have checked := checked
  unfold testPowers at checked
  have t := take checked hi
  rw [Bool.or_eq_true] at t
  rcases t with skip|s
  · rcases first with e|e <;> simp [e] at skip
  have both := take s hj
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at both
  rcases diff with e|e
  · have eq : 3^(2+i)%modulus = (5^(3+j)+2)%modulus := by
      rw [← ha,e,Nat.add_mod,hb,← Nat.add_mod]
    simp [eq] at both
  · have eq : 5^(3+j)%modulus = (3^(2+i)+2)%modulus := by
      rw [← hb,e,Nat.add_mod,ha,← Nat.add_mod]
    simp [eq] at both

private theorem impossiblePair {u v n : Nat} (hu : 25 < u) (hv : 25 < v)
    (diff : u = v+2 ∨ v = u+2) (du : u ∣ 15^n) (dv : v ∣ 15^n)
    (d3 : 3 ∣ u) (d5 : 5 ∣ v) : False := by
  obtain ⟨x,rfl⟩ := pure three five rfl du (by omega)
  obtain ⟨y,rfl⟩ := pure five three rfl dv (by omega)
  apply noLargePowers _ _ diff
  · apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_right (by decide : 3>0) (show x≤1 by omega)
    omega
  · apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_right (by decide : 5>0) (show y≤2 by omega)
    omega

/-- No bound on either the endpoint or the number of factors. -/
theorem classifySmooth {c b : Nat} {xs : List Nat} (ch : chain 5 xs) :
    Solution c b xs ↔ c = 27 ∧ b = 23 ∧ xs = [5,5,3] := by
  by_cases small : c < 65536
  · exact classifySmall small
  constructor
  · intro sol
    obtain ⟨d,h,rep⟩ := (cancel _ _ _).mp sol
    have hd := rep.2.2.1
    have e := rep.2.2.2.2.2
    have div : c*(c-2) ∣ 15^xs.length := by
      apply Nat.dvd_trans _ (smooth ch)
      rw [← e, show d=d-2+1+1 by omega, block, block]
      rw [show b+2*(d-2+1+1)=c by omega, show b+2*(d-2+1)=c-2 by omega, ← Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    have u := Nat.dvd_trans (Nat.dvd_mul_right _ _) div
    have v := Nat.dvd_trans (Nat.dvd_mul_left _ _) div
    exfalso
    rcases support (by omega) u with p|p <;> rcases support (by omega) v with q|q
    · omega
    · exact impossiblePair (by omega) (by omega) (by omega) u v p q
    · exact impossiblePair (by omega) (by omega) (by omega) v u q p
    · omega
  · rintro ⟨rfl,rfl,rfl⟩
    exact example27

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.classifySmooth

