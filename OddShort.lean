import OddSaving

namespace DoubleFactorial.Odd.Uniform
open Rank

theorem slotThree {b d : Nat} {xs : List Nat} (rep : Represents b d xs) :
    3^(total 3 xs-(d-1)/2) ≤ b+2*d := by
  obtain ⟨i,lo,hi,dv⟩ := adjacent rep
  by_cases h : 3 ∣ b+2*i
  · have co := (Orders.three.2 (b+2*i+2)).resolve_left (by omega)
    have := Nat.le_of_dvd (by omega : 0<b+2*i) ((co.pow_left _).dvd_of_dvd_mul_right dv)
    omega
  have co := (Orders.three.2 (b+2*i)).resolve_left h
  have := Nat.le_of_dvd (by omega : 0<b+2*i+2) ((co.pow_left _).dvd_of_dvd_mul_left dv)
  omega

private theorem balance {b d m L : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) (large : 65536≤m) (ht : m≤2^L) :
    let T := total 3 (m::xs)
    let k := T-(d-1)/2
    T≤4*L*k ∧ k*d≤4*L*T := by
  let T := total 3 (m::xs)
  let k := T-(d-1)/2
  have ⟨a,o,l,tail⟩ := rep.2.2.2.2.1
  have sav := Mass.savingList (show chain m (m::xs) from ⟨a,o,Nat.le_refl _,tail⟩)
    (Nat.le_refl _) large
  have ref := reflected b d
  rw [rep.2.2.2.2.2] at ref
  have pm : 1<m := by omega
  have small : 2^T*m^(2*d) ≤ m^(4*T) := by
    apply Nat.le_trans _ sav
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ ref
    rw [Nat.pow_mul,Nat.pow_two]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) _
  constructor
  · have mul : 2*d≤4*T := (Nat.pow_le_pow_iff_right pm).mp
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos T)) small)
    have sm : 2^T ≤ m^(4*T-2*d) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2*d) (by omega : 0<m))
      rw [← Nat.pow_add,Nat.sub_add_cancel mul]
      exact small
    have j := Nat.le_trans sm (Nat.pow_le_pow_left ht _)
    rw [← Nat.pow_mul] at j
    have h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp j
    have bd : 4*T-2*d≤4*k := by unfold k; omega
    change T≤4*L*k
    rw [Nat.mul_comm 4 L, Nat.mul_assoc]
    exact Nat.le_trans h (Nat.mul_le_mul_left _ bd)
  · have low : 2^k≤b+2*d := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) _)
      (slotThree rep)
    have high : (b+2*d)^d ≤ m^(4*T) := by
      apply Nat.le_trans _ sav
      apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos T))
      exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by omega : 0<b+2)) _) ref
    have cap := Nat.le_trans (Nat.pow_le_pow_left low d) (Nat.le_trans high (Nat.pow_le_pow_left ht _))
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_left_comm L 4,← Nat.mul_assoc] at cap
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp cap

/-- No upper bound on any variable. A single logarithm of the largest
    residual index controls the length, even with arbitrary repetitions. -/
theorem shortBlock {b d m : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (large : 65536≤m) : 12*d≤m ∧ d≤8*(m.log2+1) := by
  let L := m.log2+1
  let T := total 3 (m::xs)
  let k := T-(d-1)/2
  have pl : 17≤L := by
    have := (Nat.le_log2 (by omega : m≠0)).mpr (show 2^16≤m from large)
    unfold L; omega
  have top : m<2^L :=
    Nat.lt_of_not_ge (fun h => Nat.not_succ_le_self _ ((Nat.le_log2 (by omega)).mpr h))
  have low : 2^(L-1)≤m := Nat.log2_self_le (by omega)
  obtain ⟨x,y⟩ := balance rep large (Nat.le_of_lt top)
  change T≤4*L*k at x
  change k*d≤4*L*T at y
  have mt : m≤6*T+1 := by
    have := Mass.index rep.2.2.2.2.1.2.1
    unfold T; rw [total]; omega
  have pk : 0<k := by
    by_cases h : k=0
    · rw [h,Nat.mul_zero] at x
      omega
    omega
  have q := Nat.le_trans y (Nat.mul_le_mul_left (4*L) x)
  rw [← Nat.mul_assoc,Nat.mul_comm k d] at q
  have bd := Nat.le_of_mul_le_mul_right q pk
  rw [Nat.mul_mul_mul_comm] at bd
  have a := Nat.le_trans (Mass.polynomial (a:=192) (by decide : 3≤17) (by decide) pl) low
  rw [Nat.mul_assoc] at a
  have twelve : 12*d≤m := by omega
  have h : T≤2*k := by unfold k; omega
  have e := Nat.le_trans y (Nat.mul_le_mul_left (4*L) h)
  rw [← Nat.mul_assoc,Nat.mul_right_comm 4 L,Nat.mul_comm k d] at e
  exact ⟨twelve,Nat.le_of_mul_le_mul_right e pk⟩

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.shortBlock
