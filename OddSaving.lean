import OddIndex

/-! Uniform saving over the estimate W ≤ m^(2T), where T is the order at 3.
    This argument uses neither a prime table nor a height inequality. -/
namespace DoubleFactorial.Odd.Mass
open Rank

theorem middle (b d : Nat) : block b d ≤ (b+d+1)^d := by
  induction d using Nat.strongRecOn generalizing b with
  | ind d ih =>
    match d with
    | 0 => exact Nat.le_refl _
    | 1 => simp [block]
    | d+2 =>
      have h : (b+2*(d+2))*(b+2)+(d+1)*(d+1)=(b+(d+2)+1)^2 := by grind
      have inner := ih d (by omega) (b+2)
      rw [show b+2+d+1=b+(d+2)+1 by omega] at inner
      rw [block,Uniform.front,← Nat.mul_assoc,Nat.add_comm d 2,Nat.pow_add]
      rw [Nat.add_comm 2 d]
      exact Nat.mul_le_mul (Nat.le.intro h) inner

private theorem defect {n k : Nat} (h : n<2^k) : n ≤ 4*ord 3 n + 2*k := by
  induction k generalizing n with
  | zero => rw [Nat.pow_zero] at h; omega
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have w := ih (n:=n/3) (by omega)
    rw [recEq (by decide : 1<3) n]
    unfold half
    omega

theorem polynomial {a n r : Nat} (big : 3≤r) (fit : a*r*r≤2^(r-1)) (nr : r≤n) :
    a*n*n ≤ 2^(n-1) := by
  induction nr with
  | refl => exact fit
  | @step n lo ih =>
    have lower : 3≤n := Nat.le_trans big lo
    have b : (n+1)*(n+1)≤2*(n*n) := by
      have t := Nat.mul_le_mul_left n (show 3≤n by omega)
      rw [Nat.succ_mul,Nat.mul_succ]; omega
    have t := Nat.mul_le_mul_left a b
    rw [← Nat.mul_assoc a (n+1),Nat.mul_left_comm a 2,← Nat.mul_assoc a n] at t
    rw [show n+1-1=n-1+1 by omega,Nat.pow_succ']
    exact Nat.le_trans t (Nat.mul_le_mul_left _ ih)

private theorem near {u : Nat} (odd : u%2=1) (large : 4096≤u) :
    2^(ord 3 u)*df u^2≤u^(4*ord 3 u) := by
  let i := (u-1)/2
  let v := ord 3 u
  let k := u.log2+1
  have pk : 13≤k := by
    have := (Nat.le_log2 (by omega : u≠0)).mpr (show 2^12≤u from large)
    unfold k; omega
  have top : u<2^k :=
    Nat.lt_of_not_ge (fun h => Nat.not_succ_le_self _ ((Nat.le_log2 (by omega)).mpr h))
  have low : 2^(k-1)≤u := Nat.log2_self_le (by omega)
  have tk := polynomial (a:=13) (by decide : 3≤13) (by decide) pk
  have iu : i≤2*v+k := by have := defect top; unfold i v; omega
  have vi : v≤i := by
    have := Rank.size (by decide : 1<3) (by omega : 0<u)
    unfold i v; omega
  have kv : 2*(k*k)≤v := by
    rw [Nat.mul_assoc] at tk
    have := index odd
    have : 0<k*k := Nat.mul_pos (by omega) (by omega)
    unfold v; omega
  have g := middle 1 i
  have eq := split 1 i
  rw [show 1+2*i=u by unfold i; omega,show df 1=1 by rfl] at eq
  simp only [Nat.mul_one] at eq
  have bound : 2*(1+i+1)^2≤u^2 := by
    have z : 4≤i := by unfold i; omega
    have t := Nat.mul_le_mul_left i z
    rw [show u=2*i+1 by unfold i; omega,Nat.pow_two,Nat.pow_two]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_assoc,
      Nat.mul_left_comm i 2] at *
    omega
  have saving : 2^i*df u^2 ≤ u^(2*i) := by
    rw [eq,Nat.pow_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left g 2))
    rw [Nat.pow_right_comm (1+i+1),← Nat.mul_pow]
    exact Nat.pow_le_pow_left bound _
  change 2^v*df u^2≤u^(4*v)
  by_cases l : i≤2*v
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) vi))
      (Nat.le_trans saving (Nat.pow_le_pow_right (by omega) (by omega)))
  have loss : u^(2*k)≤2^(i-v) := by
    apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt top) _)
    rw [← Nat.pow_mul,Nat.mul_left_comm]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=2*k) (by omega : 0<u))
  apply Nat.le_trans (Nat.mul_le_mul_left _ loss)
  rw [Nat.mul_right_comm,← Nat.pow_add,Nat.add_sub_cancel' vi,← Nat.pow_add]
  exact Nat.le_trans saving (Nat.pow_le_pow_right (by omega) (by omega))

theorem saving {u m : Nat} (odd : u%2=1) (le : u≤m) (large : 65536≤m) :
    2^(ord 3 u)*df u^2 ≤ m^(4*ord 3 u) := by
  by_cases high : 4096≤u
  · exact Nat.le_trans (near odd high) (Nat.pow_le_pow_left le _)
  have aux {r j : Nat} (a : u≤r) (b : (u-1)/2*2≤j*ord 3 u)
      (small : 2*r^j≤65536^4) (pr : 0<r) : 2^(ord 3 u)*df u^2 ≤ m^(4*ord 3 u) := by
    have h := Nat.pow_le_pow_left (Nat.le_trans (single odd) (Nat.pow_le_pow_left a _)) 2
    rw [← Nat.pow_mul] at h
    have z := Nat.le_trans h (Nat.pow_le_pow_right pr b)
    rw [Nat.pow_mul] at z
    apply Nat.le_trans (Nat.mul_le_mul_left _ z)
    rw [← Nat.mul_pow,Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans small (Nat.pow_le_pow_left large _)) _
  by_cases low : u<1024
  · exact aux (r:=1024) (j:=6) (by omega) (by have := index odd; omega) (by decide) (by decide)
  apply aux (r:=4096) (j:=5) (by omega) _ (by decide) (by decide)
  rw [recEq (by decide : 1<3) u,recEq (by decide : 1<3) (u/3)]
  unfold half
  omega

theorem savingList {b m : Nat} {xs : List Nat} (ch : chain b xs)
    (le : b≤m) (large : 65536≤m) : 2^(total 3 xs)*value xs^2 ≤ m^(4*total 3 xs) := by
  induction xs generalizing b with
  | nil => simp [value,total]
  | cons u us ih =>
    obtain ⟨_,o,l,tail⟩ := ch
    change 2^(total 3 (u::us))*(df u*value us)^2 ≤ _
    rw [total,Nat.mul_pow,Nat.pow_add,Nat.mul_add,Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (saving o (by omega) large) (ih tail (by omega))

end DoubleFactorial.Odd.Mass
#print axioms DoubleFactorial.Odd.Mass.savingList
