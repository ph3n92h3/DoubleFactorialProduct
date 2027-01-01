import OddFullIndex
import OddJoint

/-! The weighted bound for the least unit, at an arbitrary index in a
    moving square class. The inequalities do not use an analytic estimate. -/
namespace DoubleFactorial.Odd.Uniform
open Cycle Units Rank

private theorem indexedHeight {D n x : Nat} (ev : 2 ∣ x) (idx : Indexed D x n)
    (free : Free D) :
    ∃ r, 0<r ∧ r*r<D ∧ 0<n ∧
      x≤2^((4*(2*r)*widths (2*r)+1)*n) := by
  obtain ⟨u,v,_,pv,g,mi,eq⟩ := idx
  have even : 2 ∣ X D u v n := by rw [←eq]; exact ev
  have md := classMod even (norm g n)
  obtain ⟨r,δ,pr,hd,top,h⟩ := splitRoot md
  have odd := oddIndex g even
  have l := leastX md ⟨v,pv,g,mi⟩ free h hd top
  refine ⟨r,pr,by omega,by omega,?_⟩
  rw [eq,Nat.pow_mul,Nat.pow_succ']
  exact Nat.le_trans (powerUpper g n) (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 l) _)

private theorem twoBits {N : Nat} (p : 2≤N) : 2≤widths N :=
  Nat.succ_le_succ ((Nat.le_log2 (by omega)).mpr p)

/-- A quadratic inequality for *every* index, including the least unit. -/
theorem indexedPair {b m D n : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (idx : Indexed D (b+3) n) (free : Free D) :
    m*m < (36*n)*(36*n)*D := by
  by_cases one : n=1
  · subst n
    obtain ⟨s,t,_,pt,g,mi,e⟩ := idx
    exact quadraticPair rep (fundamentalIff.mpr ⟨s,t,pt,g,mi,e⟩) free
  have ob := rep.2.1
  obtain ⟨r,pr,rd,pn,h⟩ := indexedHeight (by omega) idx free
  let N := 2*r
  have p : 2≤N := by unfold N; omega
  let L := widths N
  have bits : 2≤L := twoBits p
  have lt : m < (36*n)*r := by
    apply Nat.lt_of_not_ge
    intro big
    have aux : (36*n)*r = 18*(N*n) := by unfold N; grind
    rw [aux] at big
    have a := Nat.mul_le_mul_right n p
    have a' := Nat.mul_le_mul_left N (show 2≤n by omega)
    have low := unitTailBits (m:=m) (xs:=xs) (k:=(8*N+1)*n) p
      (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 8]; omega)
    have t : b+3≤2^((4*N*L+1)*n) := h
    have high := Nat.mul_le_mul t t
    rw [pairSquare rep,← Nat.pow_add,← Nat.add_mul] at high
    have comp : (4*N*L+1+(4*N*L+1))*n ≤ (8*N+1)*n*L := by
      rw [Nat.mul_right_comm (8*N+1),Nat.add_mul (8*N),Nat.one_mul]
      apply Nat.mul_le_mul_right
      rw [Nat.mul_assoc 4,Nat.mul_assoc 8]
      omega
    have := Nat.le_trans high (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) comp) low)
    omega
  have s := Nat.mul_le_mul lt lt
  rw [Nat.mul_mul_mul_comm (36*n)] at s
  have := Nat.le_trans s (Nat.mul_le_mul_left _ (Nat.le_of_lt rd))
  rw [Nat.succ_mul,Nat.mul_succ] at this
  omega

theorem indexedWindow {b d i m D n : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) (idx : Indexed D (b+2*i+1) n) (free : Free D) :
    m*m < (18*(d*n)+4)*(18*(d*n)+4)*D := by
  have ob := rep.2.1
  have mb := rep.2.2.2.2.1.2.2.1
  have hd := rep.2.2.1
  obtain ⟨r,pr,rd,pn,h⟩ := indexedHeight (by omega) idx free
  let N := 2*r
  let L := widths N
  have p : 2≤N := by unfold N; omega
  have bits : 2≤L := twoBits p
  have lt : m < (18*(d*n)+4)*r := by
    apply Nat.lt_of_not_ge
    intro big
    have aux : (18*(d*n)+4)*r = 9*N*(n*d)+2*N := by unfold N; grind
    rw [aux] at big
    have a := Nat.mul_le_mul_right (n*d) p
    have low := unitTailBits (m:=m) (xs:=xs) (k:=(4*N+1)*(n*d)) p
      (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 4]; rw [Nat.mul_assoc 9] at big; omega)
    have len : 2*d≤m := by
      have := Nat.le_mul_of_pos_left d pn
      rw [Nat.mul_assoc 9] at big
      omega
    change b+2*i+1≤2^((4*N*L+1)*n) at h
    have c : b+2*d < 2^((4*N*L+1)*n+1) := by rw [Nat.pow_succ]; omega
    have u := upperBlock (d:=d) (b:=b) (Nat.le_refl _)
    rw [rep.2.2.2.2.2] at u
    have v := Nat.lt_of_le_of_lt (Nat.le_trans low u) (Nat.pow_lt_pow_left c (by omega))
    rw [← Nat.pow_mul] at v
    have l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp v
    change (4*N+1)*(n*d)*L < _ at l
    rw [Nat.mul_right_comm (4*N+1),← Nat.mul_assoc _ n d] at l
    have f := Nat.lt_of_mul_lt_mul_right l
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul] at f
    have := Nat.mul_le_mul_right n bits
    omega
  have s := Nat.mul_le_mul lt lt
  rw [Nat.mul_mul_mul_comm (18*(d*n)+4)] at s
  have := Nat.le_trans s (Nat.mul_le_mul_left _ (Nat.le_of_lt rd))
  rw [Nat.succ_mul,Nat.mul_succ] at this
  omega

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.indexedPair
#print axioms DoubleFactorial.Odd.Uniform.indexedWindow
