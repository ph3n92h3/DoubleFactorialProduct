import OddIndexedClass

/-! A uniform constant for all indices at one position. Both the
    position and the bound are independent of the Pell coefficient. -/
namespace DoubleFactorial.Odd.Lucas
open Rank Units Uniform Cycle

/-- Lifting to the cube preserves the whole 3-part up to n².
    Coprimality then charges only one of the two neighbours. -/
theorem singleLift {a u n k : Nat} (ev : 2 ∣ a+1) (ex : Expansion (a+1) u n)
    (h : 3^k ∣ a*(a+2)) : 3^k ≤ (8*n^2)*u^3 := by
  obtain ⟨hu,D,v,g,e⟩ := ex
  rw [e] at ev
  have odd := oddIndex g ev
  have pn : 0<n := by omega
  have pos : 0<u^3 := Nat.pow_pos (by omega)
  by_cases z : k=0
  · rw [z,Nat.pow_zero]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos pn)) pos
  have t : a*(a+2) = D*(Y D u v n*Y D u v n) := by
    have eq := norm g n
    unfold UnitEq at eq
    rw [←e] at eq
    grind
  rw [t] at h
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : 1≤k)) h
  have hit := liftNorm g Orders.three (by decide) (threeNorm g ev d) h
  let s := X D u v 3
  have ps : 1<s := Nat.lt_of_lt_of_le
    (Nat.lt_of_lt_of_le (by decide : 1<2^3) (Nat.pow_le_pow_left hu 3)) (growth _)
  have pair : D*(Y D u v 3*Y D u v 3)=(s-1)*(s+1) := by
    have eq : s*s=D*(Y D u v 3*Y D u v 3)+1 := norm g 3
    have := Nat.sub_add_cancel (by omega : 1≤s)
    grind
  rw [Nat.mul_mul_mul_comm,← Nat.mul_assoc,Nat.mul_right_comm,pair, Nat.mul_assoc] at hit
  have up : 3^k≤(s+1)*(n*n) := by
    rcases Orders.three.2 (s-1) with dv | co
    · have c := (Orders.three.2 (s+1)).resolve_left (by omega)
      rw [Nat.mul_left_comm] at hit
      have m := Nat.le_of_dvd (Nat.mul_pos (by omega : 0<s-1) (Nat.mul_pos pn pn))
        ((c.pow_left k).dvd_of_dvd_mul_left hit)
      exact Nat.le_trans m (Nat.mul_le_mul_right _ (by omega))
    exact Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.mul_pos pn pn))
      ((co.pow_left k).dvd_of_dvd_mul_left hit)
  have cs : s≤4*u^3 := Units.cube g
  rw [Nat.pow_two n,Nat.mul_right_comm]
  exact Nat.le_trans up (Nat.mul_le_mul_right _ (by omega))

private theorem cost {A B C L T n : Nat} (p : 0<C) (small : 3*C≤3*L+1)
    (step : ((C+1)^2)^A ≤ (C^2)^A*2^B)
    (base : (8*(3*L+1)^2)^A ≤ 2^(B*L))
    (lo : L≤T) (cap : n≤3*T+1) : (8*n^2)^A ≤ 2^(B*T) := by
  apply Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left cap 2)) A)
  clear cap
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le lo
  induction r with
  | zero => exact base
  | succ r ih =>
    let j := L+r
    have le : L≤j := Nat.le_add_right L r
    specialize ih le
    change (8*(3*j+1)^2)^A ≤ 2^(B*j) at ih
    change (8*(3*(j+1)+1)^2)^A ≤ 2^(B*(j+1))
    have h : C*(3*(j+1)+1)≤(C+1)*(3*j+1) := by
      rw [Nat.succ_mul C,show 3*(j+1)+1=3*j+1+3 by omega,Nat.mul_add C _ 3,Nat.mul_comm C 3]
      omega
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos p) : 0<(C^2)^A)
    rw [← Nat.mul_pow,Nat.mul_left_comm (C^2),← Nat.mul_pow]
    apply Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h 2)) _)
    rw [Nat.mul_pow (C+1),Nat.mul_left_comm 8,Nat.mul_pow ((C+1)^2),Nat.mul_succ B,
      Nat.pow_add,Nat.mul_comm (2^(B*j)),← Nat.mul_assoc]
    exact Nat.mul_le_mul step ih

private theorem expense {u n A K k H : Nat} (pos : 0<u) (high : 81≤n)
    (lifted : 3^k≤8*n^2*u^3) (poly : (8*n^2)^A≤2^K) (height : (u^n)^2≤2^H) :
    3*k*(A*81) ≤ 2*K*81+H*(3*A) := by
  have base : 2^(3*k) ≤ (8*n^2)^2*(u^2)^3 := by
    rw [Nat.pow_mul,Nat.pow_right_comm u,← Nat.mul_pow]
    exact Nat.le_trans (Nat.pow_le_pow_left (by decide : 2^3≤3^2) k)
      (by rw [Nat.pow_right_comm 3]; exact Nat.pow_le_pow_left lifted 2)
  have h := Nat.pow_le_pow_left base (A*81)
  rw [← Nat.pow_mul,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at h
  have x := Nat.le_trans h (Nat.mul_le_mul
    (show (8*n^2)^(2*(A*81))≤(2^K)^(2*81) by
      rw [show 2*(A*81)=A*(2*81) by grind,Nat.pow_mul]
      exact Nat.pow_le_pow_left poly _)
    (show (u^2)^(3*(A*81))≤(2^H)^(3*A) by
      rw [show 3*(A*81)=81*(3*A) by grind,Nat.pow_mul,Nat.pow_right_comm u]
      apply Nat.pow_le_pow_left
      exact Nat.le_trans (Nat.pow_le_pow_left
        (Nat.pow_le_pow_right pos high) 2) height))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add] at x
  rw [show 2*K*81=K*(2*81) by grind]
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp x

private theorem testSize {b m z d n : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) (p : Test n z d (m::xs)) : 2*n≤m+1 := by
  obtain ⟨q,e,pr,l,o,_,h,pe,_,dv,_⟩ := p
  have a := Five.inDf pr l o o (Nat.le_refl _)
  have sub := Nat.dvd_trans a (Nat.dvd_trans
    (by simpa only [Nat.pow_one] using Nat.pow_dvd_pow (df q) (by omega : 1≤2*e)) dv)
  have := primeCap pr l o (Five.headChain rep) sub
  omega

private theorem smallCap {d t T : Nat} (hd : 2≤d) (ht : 81≤t)
    (budget : (t-2)*d≤38*T)
    (h : 3*(T-(d-1)/2)*(5*81) ≤ 2*(3*T)*81+(t+1+(t+1))*(3*5)) : False := by
  have a := Nat.mul_le_mul_right (d-2) (by omega : 79≤t-2)
  rw [Nat.mul_sub,Nat.mul_sub] at a
  by_cases e : d=2
  · rw [e] at h budget; omega
  omega

/-- Every expansion at the 3-adically selected position has index below 81.
    The case split concerns estimates for the head, with no upper cutoff. -/
theorem indexCap (height : PairBound) {b d i m u n : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) (lo : 1≤i) (hi : i<d)
    (ad : 3^(total 3 (m::xs)-(d-1)/2) ∣ (b+2*i)*(b+2*i+2))
    (ex : Expansion (b+2*i+1) u n) : n<81 := by
  apply Nat.lt_of_not_ge
  intro high
  have tst := (fullAt rep lo hi ex (by omega) (shapeAt height rep lo hi ad ex)).1
  have size : 2*n≤m+1 := tst.elim (testSize rep) (testSize rep)
  have ob := rep.2.1
  have mt : m≤6*total 3 (m::xs)+1 := by
    have := Mass.index (Five.headChain rep).2.1
    rw [total]; omega
  have cap : n≤3*total 3 (m::xs)+1 := by omega
  have lift := singleLift (a:=b+2*i) (by omega) ex ad
  obtain ⟨hu,D,v,g,eq⟩ := ex
  have low : u^n≤b+2*i+1 := by rw [eq]; exact growth _
  by_cases bd : m<100000
  · let t := (b+2*d).log2
    have ht : 81≤t := (Nat.le_log2 (by omega)).mpr (Nat.le_trans
      (Nat.pow_le_pow_right (by decide) high) (Nat.le_trans
        (Nat.pow_le_pow_left hu n) (by omega)))
    have ub : b+2*d<2^(t+1) :=
      Nat.lt_of_not_ge fun h => Nat.not_succ_le_self _ ((Nat.le_log2 (by omega)).mpr h)
    have up : (u^n)^2≤2^(t+1+(t+1)) := by
      rw [Nat.pow_two,Nat.pow_add]
      exact Nat.mul_le_mul (by omega) (by omega)
    have poly := cost (A:=5) (B:=3) (C:=8) (L:=27) (by decide)
      (by decide) (by decide) (by decide) (by omega) cap
    exact smallCap rep.2.2.1 ht (Five.sandwich rep
      (Five.slope (L:=17) (by omega) (by decide) (by decide)) (by omega)).1
      (expense (by omega) high lift poly up)
  obtain ⟨k,sm,ub⟩ := largeControl height rep lo hi (by omega)
  have up : (u^n)^2≤2^(128+1613*m/1000*11+1) := by
    rw [Nat.pow_two,Nat.pow_succ]
    have eq : (b+2*i+1)*(b+2*i+1)=(b+2*i)*(b+2*i+2)+1 := by grind
    have a := Nat.mul_le_mul low low
    have := Nat.pow_pos (n:=128+1613*m/1000*11) (by decide : 0<2)
    omega
  have poly := cost (A:=32) (B:=1) (C:=256) (L:=2048) (by decide)
    (by decide) (by decide +kernel) (by decide +kernel) (by omega) cap
  have := expense (by omega) high lift poly up
  omega

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.indexCap
