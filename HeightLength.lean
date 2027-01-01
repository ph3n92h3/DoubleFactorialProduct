import OddClassification
import HeightSlopes
import HeightBlock

namespace DoubleFactorial.Odd
open Cover

private theorem slopeBound {n r m a : Nat} {xs : List Nat} (ch : chain m (m::xs))
    (max : m/2≤n) (top : n≤49999) (ok : (Plane.mk a 0 0).check 3 16 1 n=true)
    (lower : 2^r≤value (m::xs)) : r*256≤a*T 3 (m::xs) := by
  have h := Plane.sum (by decide : 0<3) ok top ch max
  simp only [Plane.cost,Nat.zero_mul,Nat.add_zero] at h
  have s := Nat.le_trans (Nat.pow_le_pow_left lower 256) (sizeBound ch (by omega))
  rw [← Nat.pow_mul] at s
  exact Nat.le_trans ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp s) h

/-- From only the upper bound on the largest residual index, all lengths
    above 64 are impossible. The binary height and multiplicities are arbitrary. -/
theorem lengthBound {b d m : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (large : 65536≤b+2*d) (cap : m<100000) : d≤64 := by
  have ⟨hm,om,mb,tail⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨hm,om,Nat.le_refl _,tail⟩
  have two := rep.2.2.1
  have floor (r : Nat) (h : 2^r≤m) : 2^(r*d)≤value (m::xs) := by
    rw [Nat.pow_mul,← rep.2.2.2.2.2]
    exact Nat.le_of_lt (lowerBlock (by omega) (by omega))
  have v := logOrder rep (totalDiv (by decide : 1<3) (by decide) ch)
  have t : 16≤(b+2*d).log2 := (Nat.le_log2 (by omega)).mpr large
  have l := logLower rep large
  by_cases short : d≤64
  · exact short
  have base := Nat.mul_le_mul_left ((b+2*d).log2-2) (show 65≤d by omega)
  by_cases very : 64≤(b+2*d).log2
  · have s := slopeBound ch (by omega) (by decide) slope49999 l
    have p := Nat.mul_le_mul_right d (show 62≤(b+2*d).log2-2 by omega)
    have l2 := Nat.mul_le_mul_right (d-65) (show 62≤(b+2*d).log2-2 by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at l2
    omega
  have mid : m<16384 := by
    apply Nat.lt_of_not_ge
    intro largeM
    have low := headBound (m:=m) (r:=8192) (by decide : 0<3) (by omega) xs
    rw [show V 3 8192=4095 by decide +kernel] at low
    by_cases a : m<32768
    · have z := slopeBound ch (by omega) (by decide) slope16383 (floor 14 (by omega))
      omega
    by_cases a' : m<65536
    · have z := slopeBound ch (by omega) (by decide) slope32767 (floor 15 (by omega))
      omega
    have z := slopeBound ch (by omega) (by decide) slope49999 (floor 16 (by omega))
    omega
  have p := Nat.mul_le_mul_right d (show 14≤(b+2*d).log2-2 by omega)
  have small : m<2500 := by
    apply Nat.lt_of_not_ge
    intro high
    have low := headBound (m:=m) (r:=1250) (by decide : 0<3) (by omega) xs
    rw [show V 3 1250=625 by decide +kernel] at low
    have s := slopeBound ch (by omega) (by decide) slope8191 l
    omega
  have s := slopeBound ch (by omega) (by decide) slope1249 l
  have l2 := Nat.mul_le_mul_right (d-65) (show 14≤(b+2*d).log2-2 by omega)
  rw [Nat.mul_sub,Nat.mul_sub] at l2
  omega

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.lengthBound
