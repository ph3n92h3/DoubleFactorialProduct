import HeightBlock
import OddShort
namespace DoubleFactorial.Odd
open Rank

/-- Combining the single-slot bound with the saving over m^(2T)
    and the lower bound for the full block. -/
theorem twiceLog {b m d : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (large : 65536≤m) : d≤2*(m.log2+1) := by
  let T := total 3 (m::xs)
  have ⟨a,o,l,t⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨a,o,Nat.le_refl _,t⟩
  have twelve := (Uniform.shortBlock rep large).1
  have sav := Mass.savingList ch (Nat.le_refl _) large
  have mt : m≤6*T+1 := by
    have := Mass.index o
    unfold T; rw [total]; omega
  have w3 : 3^T ∣ value (m::xs) :=
    ((valueExact Orders.three (by decide) (by decide) ch).iff (by decide)).mpr (Nat.le_refl _)
  have lg := logOrder rep w3
  have lt : T≤(b+2*d).log2-2 := by omega
  have low := Nat.pow_le_pow_left
    (Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right d lt))
      (logLower rep (by omega))) 2
  have high : m<2^(m.log2+1) :=
    Nat.lt_of_not_ge (fun h => Nat.not_succ_le_self _ ((Nat.le_log2 (by omega)).mpr h))
  have up := Nat.le_trans (Nat.le_mul_of_pos_left (value (m::xs)^2) (Nat.two_pow_pos T)) sav
  have e := Nat.le_trans low (Nat.le_trans up (Nat.pow_le_pow_left (Nat.le_of_lt high) _))
  rw [← Nat.pow_mul,← Nat.pow_mul] at e
  have z := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp e
  change T*d*2≤(m.log2+1)*(4*T) at z
  rw [Nat.mul_right_comm T d,Nat.mul_comm 4 T,Nat.mul_left_comm,
    show 4=2*2 by decide,Nat.mul_left_comm (m.log2+1) 2,← Nat.mul_assoc T 2,
    Nat.mul_comm (m.log2+1) 2] at z
  exact Nat.le_of_mul_le_mul_left z (by omega)

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.twiceLog
