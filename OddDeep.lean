import OddFiveGap
import OddFundamental

/-! The sharp cost threshold in the Hickerson pair inequality is five.
    The proof below uses fixed congruences, not the endpoint ledgers. -/
namespace DoubleFactorial.Odd
open Rank Uniform

def Deep (w : Nat) : Prop :=
  ∀ p, PrimeDivisor p → 1<p → p%2=1 → p ∣ w → p^5 ∣ w

def DeepEstimate : Prop :=
  ∀ a w, a%2=1 → w=a*(a+2) → Deep w →
    w<2^578 ∧ ∀ R L H, 0<R → R≤2^L →
      (∀ p, PrimeDivisor p → 1<p → p%2=1 → p ∣ w → p ∣ R) →
      6000000+270*694*L ≤ 69*693*(2*H-1) → w<2^(2*H-1)

theorem Five.inDf {p n : Nat} (pr : PrimeDivisor p) (big : 1<p)
    (op : p%2=1) (o : n%2=1) (le : p≤n) : p ∣ df n := by
  have a : 1≤ord p n := by
    rw [recEq big]
    have := Nat.div_pos le pr.1
    unfold half; omega
  simpa only [Nat.pow_one] using ((dfExact pr op big o).iff big).mpr a

private theorem shortFactors {b : Nat} {xs : List Nat} (ch : chain b xs) (le : b≤15) :
    value xs ≤ 2^(7*total 3 xs) := by
  have localBound : (List.range 8).all (fun i =>
      decide (df (2*i+1) ≤ 2^(7*(half ((2*i+1)/3)+half ((2*i+1)/3/3)))))=true := by decide +kernel
  induction xs generalizing b with
  | nil => simp [total,value]
  | cons u us ih =>
    obtain ⟨_,o,l,t⟩ := ch
    have z := List.all_eq_true.mp localBound (u/2) (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq,show 2*(u/2)+1=u by omega] at z
    rw [total,Nat.mul_add,Nat.pow_add]
    apply Nat.mul_le_mul _ (ih t (by omega))
    apply Nat.le_trans z
    rw [recEq (by decide : 1<3) u,recEq (by decide : 1<3) (u/3)]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem Five.below {b H : Nat} (l : 2≤H) (h : (b+2)*(b+4)<2^(2*H-1)) :
    b+4<2^H := by
  apply Nat.lt_of_not_ge
  intro bad
  have a : 2≤2^(H-1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤H-1)
  have g : 2^(H-1)≤b+2 := by
    rw [show H=H-1+1 by omega,Nat.pow_succ] at bad
    omega
  have m := Nat.mul_le_mul g bad
  rw [←Nat.pow_add] at m
  rw [show 2*H-1=H-1+H by omega] at h
  omega

theorem noDeep (est : DeepEstimate) {b m : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) : ¬Deep (value (m::xs)) := by
  intro deep
  have sol := (cancel _ _ _).mpr ⟨2,rfl,rep⟩
  have ob := rep.2.1
  have ew := rep.2.2.2.2.2
  have eq : value (m::xs)=(b+2)*(b+4) := by
    rw [←ew]; simp only [block,Nat.mul_one]; exact Nat.mul_comm ..
  have d13 : df 13 ∣ value (m::xs) := by
    apply necessaryThirteen sol
    rintro ⟨_,e,_⟩
    rw [eq,e] at deep
    exact (by decide : ¬3^5 ∣ (23+2)*(23+4)) (deep 3 Orders.three (by decide) (by decide) (by decide))
  have ⟨hm,om,_,rest⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨hm,om,Nat.le_refl _,rest⟩
  obtain ⟨upper,tight⟩ := est (b+2) _ (by omega) eq deep
  have take (p : Nat) (ok : Five.trial p=true) (le : p≤m) :
      df p^5 ∣ value (m::xs) := by
    have pr := Five.prime ok
    simp only [Five.trial,Bool.and_eq_true,decide_eq_true_eq] at ok
    have l := ok.1.1
    have o := ok.1.2.1
    have dv := Nat.dvd_mul_right_of_dvd (Five.inDf pr l o om le) (value xs)
    exact (primePowerIff (w:=value (m::xs)) pr o l ch (by decide : 0<1)
      (by rw [Nat.pow_one]) 5).mp (deep p pr l o dv)
  have band (v R L H : Nat) (ov : v%2=1) (cap : m≤v) (pR : 0<R) (cover : df v ∣ R^26)
      (lR : R≤2^L) (pos : 2≤H) (check : 6000000+270*694*L ≤ 69*693*(2*H-1)) :
      b+4<2^H := by
    apply Five.below pos
    rw [←eq]
    apply tight R L H pR lR _ check
    intro p pr l o hit
    have z := Five.inDf pr l o ov (Nat.le_trans (primeCap pr l o ch hit) cap)
    have f := Nat.dvd_trans z cover
    exact (pr.2 _).elim id (fun t => False.elim (Nat.ne_of_gt l ((t.pow_right 26).eq_one_of_dvd f)))
  have small : m<53 := by
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.not_le_of_lt upper (Nat.le_trans (by decide +kernel : 2^578≤df 53^5)
      (Nat.le_of_dvd (positive _) (take 53 (by decide +kernel) h)))
  by_cases first : 29≤m
  · have h := band 51 307444891294245705 59 179 (by decide) (by omega)
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    have z := take 29 (by decide +kernel) first
    exact Five.Identity.exclude Five.ok4 ob ew h z
      (Nat.dvd_trans (by decide +kernel : 3^40 ∣ df 29^5) z)
  by_cases second : 23≤m
  · have h := band 27 111546435 27 145 (by decide) (by omega)
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    have z := take 23 (by decide +kernel) second
    exact Five.Identity.exclude Five.ok3 ob ew h z
      (Nat.dvd_trans (by decide +kernel : 3^25 ∣ df 23^5) z)
  by_cases third : 17≤m
  · have h := band 21 4849845 23 109 (by decide) (by omega)
      (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    have z := take 17 (by decide +kernel) third
    exact Five.Identity.exclude Five.ok2 ob ew h z
      (Nat.dvd_trans (by decide +kernel : 3^20 ∣ df 17^5) z)
  have h := band 15 15015 14 91 (by decide) (by omega)
    (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
  have pr := Five.prime (by decide +kernel : Five.trial 13=true)
  have le := primeCap pr (by decide) (by decide) ch (Nat.dvd_trans (by decide : 13 ∣ df 13) d13)
  have z := take 13 (by decide +kernel) le
  by_cases low : b+4<2^73
  · exact Five.Identity.exclude Five.ok0 ob ew low z
      (Nat.dvd_trans (by decide +kernel : 3^15 ∣ df 13^5) z)
  have height (k H : Nat) (high : ¬ b+4<2^H) (g : 2^((k-1)*7)<(2^H-2)*2^H) :
      k≤total 3 (m::xs) := by
    apply Nat.le_of_not_gt
    intro bad
    have line := Nat.le_trans (shortFactors ch (by omega))
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7*total 3 (m::xs)≤(k-1)*7))
    rw [eq] at line
    have := Nat.mul_le_mul (by omega : 2^H-2≤b+2) (by omega : 2^H≤b+4)
    omega
  by_cases mid : b+4<2^85
  · have l := height 21 73 low (by decide)
    exact Five.Identity.exclude Five.okMid ob ew mid z
      (((valueExact Orders.three (by decide) (by decide) ch).iff (by decide)).mpr l)
  have l := height 25 85 mid (by decide)
  exact Five.Identity.exclude Five.ok1 ob ew h z
    (((valueExact Orders.three (by decide) (by decide) ch).iff (by decide)).mpr l)

theorem deepOfHeads {b d m : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) (dv : df m^5 ∣ value (m::xs)) :
    Deep (value (m::xs)) := by
  intro p pr l o hit
  obtain ⟨hm,om,_,rest⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨hm,om,Nat.le_refl _,rest⟩
  have d := Five.inDf pr l o om (primeCap pr l o ch hit)
  obtain ⟨a,e⟩ := d
  rw [e,Nat.mul_pow] at dv
  exact Nat.dvd_trans (Nat.dvd_mul_right ..) dv

theorem noFiveHeads (est : DeepEstimate) {b m : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) : ¬df m^5 ∣ value (m::xs) :=
  fun dv => noDeep est rep (deepOfHeads rep dv)

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.noDeep
#print axioms DoubleFactorial.Odd.noFiveHeads
