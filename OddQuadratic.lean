import OddWeighted
import OddGrowth
import OddBlockUpper

namespace DoubleFactorial.Odd.Uniform
open Cycle Units Rank

/-- At index one, the first coordinate itself is no larger than any
    positive solution of the same Pell equation. -/
theorem leastX {x D r δ : Nat} (md : D%4=3) (one : FundamentalAt D x)
    (free : Free D) (eq : D=r*r+δ) (hd : 0<δ) (top : δ≤2*r) :
    x≤2^(4*(2*r)*widths (2*r)) := by
  obtain ⟨y,_,g,minY⟩ := one
  obtain ⟨s,t,pt,h,hs⟩ := weightedUnit eq md free hd top
  have z := minY s t h pt
  have a := Nat.mul_le_mul_left D (Nat.mul_le_mul z z)
  have b : x*x≤s*s := by unfold UnitEq at g h; omega
  apply Nat.le_trans _ hs
  apply Nat.le_of_not_gt
  intro lt
  have := Nat.mul_lt_mul_of_pos_right lt (show 0<x by omega)
  have := Nat.mul_le_mul_left s (Nat.le_of_lt lt)
  omega

theorem lastTerms {A m k : Nat} (h : A+2*k≤m+2) (big : 2≤A) : A^k≤df m := by
  induction k generalizing m with
  | zero => simpa using (show 1≤df m from pos m)
  | succ k ih =>
    match m with
    | 0 | 1 => omega
    | m+2 =>
      rw [df,Nat.pow_succ']
      exact Nat.mul_le_mul (by omega) (ih (by omega))

theorem unitTailBits {N m k : Nat} {xs : List Nat} (p : 2≤N) (room : 2*N+2*k≤m) :
    2^(k*widths N)≤value (m::xs) := by
  have l : 2^widths N≤2*N := by
    unfold widths
    rw [Nat.pow_succ,Nat.mul_comm 2 N]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (by omega))
  rw [Nat.mul_comm,Nat.pow_mul]
  exact Nat.le_trans (Nat.pow_le_pow_left l _)
    (Nat.le_trans (lastTerms (by omega) (by omega)) (Nat.le_mul_of_pos_right _ (positive xs)))

/-- A quadratic lower bound in the moving, fundamental square class.
    All multiplicities and the number of factors are unrestricted. -/
theorem quadraticPair {b m D : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (one : FundamentalAt D (b+3)) (free : Free D) :
    m*m<1296*D := by
  have ob := rep.2.1
  have ev : 2 ∣ b+3 := by omega
  obtain ⟨r,δ,pr,hd,top,eq⟩ := splitRoot (classMod ev one.choose_spec.2.1)
  have bound := leastX (classMod ev one.choose_spec.2.1) one free eq hd top
  have lt : m<18*(2*r) := by
    apply Nat.lt_of_not_ge
    intro big
    have h := Nat.mul_le_mul bound bound
    rw [pairSquare rep,← Nat.pow_add,← Nat.add_mul,show 4*(2*r)+4*(2*r)=8*(2*r) by omega] at h
    have j := unitTailBits (N:=2*r) (k:=8*(2*r)) (m:=m) (xs:=xs) (by omega) (by omega)
    omega
  have s := Nat.mul_lt_mul_of_lt_of_le lt (Nat.le_of_lt lt) (by omega : 0<18*(2*r))
  rw [Nat.mul_mul_mul_comm 18,Nat.mul_mul_mul_comm 2] at s
  omega

/-- The corresponding first-index test at any position, for any length. -/
theorem quadraticWindow {b d m i D : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) (one : FundamentalAt D (b+2*i+1)) (free : Free D) :
    m*m < ((18*d+4)*(18*d+4))*D := by
  have ob := rep.2.1
  have mb := rep.2.2.2.2.1.2.2.1
  have ev : 2 ∣ b+2*i+1 := by omega
  obtain ⟨r,δ,pr,hd,top,eq⟩ := splitRoot (classMod ev one.choose_spec.2.1)
  let N := 2*r
  let H := 4*N*widths N
  have h : b+2*i+1≤2^H := leastX (classMod ev one.choose_spec.2.1) one free eq hd top
  have pn : 2≤N := by unfold N; omega
  have lt : m<(9*d+2)*N := by
    apply Nat.lt_of_not_ge
    intro big
    have g := Nat.mul_le_mul_left d pn
    rw [Nat.add_mul,Nat.mul_assoc] at big
    have low := unitTailBits (xs:=xs) (m:=m) (k:=(4*N+1)*d) pn
      (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 4,Nat.mul_comm N d]; omega)
    have c : b+2*d < 2^(H+1) := by rw [Nat.pow_succ]; omega
    have u := upperBlock (d:=d) (b:=b) (Nat.le_refl _)
    rw [rep.2.2.2.2.2] at u
    have v := Nat.lt_of_le_of_lt (Nat.le_trans low u)
      (Nat.pow_lt_pow_left c (by have := rep.2.2.1; omega))
    rw [← Nat.pow_mul] at v
    have l := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp v
    rw [Nat.mul_right_comm (4*N+1),Nat.add_mul,Nat.one_mul] at l
    have f := Nat.lt_of_mul_lt_mul_right l
    unfold H widths at *
    omega
  have low : m<(18*d+4)*r := by
    unfold N at lt
    rwa [← Nat.mul_assoc,show (9*d+2)*2=18*d+4 by omega] at lt
  have s := Nat.mul_lt_mul_of_lt_of_le low (Nat.le_of_lt low)
    (by exact Nat.mul_pos (by omega) pr : 0<(18*d+4)*r)
  rw [Nat.mul_mul_mul_comm] at s
  exact Nat.lt_of_lt_of_le s (Nat.mul_le_mul_left _ (by omega))

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.quadraticPair
#print axioms DoubleFactorial.Odd.Uniform.quadraticWindow
