import OddDeep
import OddLocal
import PrimeQuotient
import HeightBlock

/-! Uniform consequences of fivefold divisibility for an arbitrary block. -/
namespace DoubleFactorial.Odd.Five
open Rank Uniform

def Window : Prop :=
  ∀ n : Nat, 13≤n → ∃ p, PrimeDivisor p ∧ 1<p ∧ p%2=1 ∧ n<2*p ∧ p≤n

def Estimate : Prop :=
  ∀ a w S : Nat, a%2=1 → w=a*(a+2) → 0<S →
    (∀ p, PrimeDivisor p → 1<p → p%2=1 → p ∣ w → ¬p^5 ∣ w → p ∣ S) →
    w<2^578*S^46 ∧ ∀ R L K H : Nat, 0<R → R≤2^L → S≤2^K →
      (∀ p, PrimeDivisor p → 1<p → p%2=1 → p ∣ w → p ∣ R) →
      6000000+694*(270*L+466*K) ≤ 69*693*(2*H-1) → w<2^(2*H-1)

variable {b d m : Nat} {xs : List Nat}

theorem Estimate.pair (estimate : Estimate) : DeepEstimate := by
  intro a w oa eq deep
  have both := estimate a w 1 oa eq (by decide)
    (fun p pr l o d m => False.elim (m (deep p pr l o d)))
  refine ⟨by simpa only [Nat.one_pow,Nat.mul_one] using both.1,?_⟩
  intro R L H pr bound cover check
  exact both.2 R L 0 H pr bound (by decide) cover (by omega)

theorem headChain (rep : Represents b d (m::xs)) : chain m (m::xs) := by
  have ⟨l,o,_,t⟩ := rep.2.2.2.2.1
  exact ⟨l,o,Nat.le_refl _,t⟩

theorem forced (rep : Represents b d (m::xs)) (deep : Deep (value (m::xs)))
    {p : Nat} (pr : PrimeDivisor p) (l : 1<p) (o : p%2=1) (le : p≤m) :
    df p^5 ∣ value (m::xs) := by
  have dv := Nat.dvd_mul_right_of_dvd (inDf pr l o (headChain rep).2.1 le) (value xs)
  exact (primePowerIff (w:=value (m::xs)) pr o l (headChain rep) (by decide : 0<1)
    (by rw [Nat.pow_one]) 5).mp (deep p pr l o dv)

theorem inside (rep : Represents b d (m::xs)) {p : Nat} (pr : PrimeDivisor p)
    (l : 1<p) (o : p%2=1) (le : p≤d) : p≤m := by
  let a := (b+p)/2
  let j := p-a%p
  have hj := Nat.mod_lt a pr.1
  have one : 1≤j := by unfold j; omega
  have up : j≤d := by unfold j; omega
  apply primeCap pr l o (headChain rep)
  rw [← rep.2.2.2.2.2]
  apply Nat.dvd_trans _ (Four.term (b:=b) (d:=d) (n:=b+2*j) ⟨j,one,up,rfl⟩)
  refine ⟨2*(a/p)+1,?_⟩
  rw [Nat.mul_add,Nat.mul_left_comm p 2,Nat.mul_one]
  have := Nat.mod_add_div a p
  have ob := rep.2.1
  unfold j
  have ha : 2*a=b+p := by unfold a; omega
  omega

theorem highSlot (rep : Represents b d (m::xs)) (deep : Deep (value (m::xs)))
    {p : Nat} (pr : PrimeDivisor p) (l : 1<p) (o : p%2=1) (le : p≤m) (hi : d≤2*p) :
    p^4≤b+2*d := by
  have dv := Nat.dvd_mul_right_of_dvd (inDf pr l o (headChain rep).2.1 le) (value xs)
  have v := deep p pr l o dv
  rw [← rep.2.2.2.2.2] at v
  apply requiredBound (by have := rep.2.2.1; omega)
  refine ⟨p,1,4,pr,((Orders.two.2 p).resolve_left (by omega)).symm,rfl,v,?_⟩
  intro bad
  have h := ((Primorial.factorialExact l pr (d-1)).iff l).mp bad
  have k : (d-1)/p<2 := (Nat.div_lt_iff_lt_mul pr.1).mpr (by omega)
  rw [Primorial.order] at h
  split at h
  · rw [Primorial.order,dite_eq_right (by omega)] at h
    omega
  omega

theorem initial (rep : Represents b d (m::xs)) (deep : Deep (value (m::xs))) :
    13≤m := by
  have pr := prime (by decide +kernel : trial 13=true)
  have sol := (cancel _ _ _).mpr ⟨d,rfl,rep⟩
  have dv : df 13 ∣ value (m::xs) := by
    apply necessaryThirteen sol
    rintro ⟨a,c,e⟩
    rw [e] at deep
    exact (by decide : ¬3^5 ∣ value [5,5,3]) (deep 3 Orders.three (by decide) (by decide) (by decide))
  exact primeCap pr (by decide) (by decide) (headChain rep) (Nat.dvd_trans (by decide : 13 ∣ df 13) dv)

theorem high (win : Window) (rep : Represents b d (m::xs)) (deep : Deep (value (m::xs))) :
    14≤(b+2*d).log2 ∧ 4*(m.log2-1)≤(b+2*d).log2 := by
  have hd := rep.2.2.1
  have a := initial rep deep
  obtain ⟨p,pr,l,o,h,k⟩ := win (max d m) (by omega)
  have le : p≤m := by
    by_cases z : p≤m
    · exact z
    exact inside rep pr l o (by omega)
  have bound := highSlot rep deep pr l o le (by omega)
  constructor
  · apply (Nat.le_log2 (by omega)).mpr
    by_cases u : 13≤p
    · exact Nat.le_trans (by decide : 2^14≤13^4) (Nat.le_trans (Nat.pow_le_pow_left u _) bound)
    exact Nat.le_trans (by decide : 2^14≤13^4)
      (highSlot rep deep (prime (by decide +kernel : trial 13=true)) (by decide) (by decide) a (by omega))
  apply (Nat.le_log2 (by omega)).mpr
  rw [Nat.mul_comm, Nat.pow_mul]
  have z := Nat.log2_self_le (n:=m) (by omega)
  have low := (Nat.le_log2 (by omega : m≠0)).mpr (show 2^1≤m by omega)
  rw [show m.log2=m.log2-1+1 by omega, Nat.pow_succ] at z
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega : 2^(m.log2-1)≤p) _) bound

theorem tail (est : Estimate) (rep : Represents b d (m::xs)) (deep : Deep (value (m::xs)))
    {S : Nat} (ps : 0<S)
    (small : ∀ p, PrimeDivisor p → 1<p → p%2=1 → p<d → p ∣ S) :
    (b+2*d-2)*(b+2*d)<2^578*S^46 ∧ ∀ R L K H : Nat, 0<R → R≤2^L → S≤2^K →
      (∀ p, PrimeDivisor p → 1<p → p%2=1 → p≤m → p ∣ R) →
      6000000+694*(270*L+466*K) ≤ 69*693*(2*H-1) → (b+2*d-2)*(b+2*d)<2^(2*H-1) := by
  have hd := rep.2.2.1
  have ob := rep.2.1
  have eq : b+2*d-2=b+2*(d-1) := by omega
  have last : b+2*d=b+2*(d-1)+2 := by omega
  have e1 : (b+2*d-2)*(b+2*d)=(b+2*(d-1))*(b+2*(d-1)+2) := by
    exact congr (congrArg Nat.mul eq) last
  have sub : (b+2*d-2)*(b+2*d) ∣ value (m::xs) := by
    rw [← rep.2.2.2.2.2]
    rw [e1]
    exact neighboursDvd (by omega) (by omega)
  have h := est (b+2*d-2) ((b+2*d-2)*(b+2*d)) S (by omega)
    (congrArg ((b+2*d-2)*·) (show b+2*d=b+2*d-2+2 by omega)) ps
  have ok : ∀ p, PrimeDivisor p → 1<p → p%2=1 → p ∣ (b+2*d-2)*(b+2*d) →
      ¬ p^5 ∣ (b+2*d-2)*(b+2*d) → p ∣ S := by
    intro p pr l o dv miss
    apply small p pr l o
    apply Nat.lt_of_not_ge
    intro le
    have five := deep p pr l o (Nat.dvd_trans dv sub)
    have f := ((valueExact pr o l (headChain rep)).iff l).mp five
    have e : Exact p (total p (m::xs)) ((b+2*d-2)*(b+2*d)) := by
      rw [e1] at dv ⊢
      exact Lucas.localExact rep (by omega) (by omega) pr l o le dv
    exact miss ((e.iff l).mpr f)
  obtain ⟨g,f⟩ := h ok
  exact ⟨g,fun R L K H pr lb ub cover => f R L K H pr lb ub
    (fun p hp l o dv => cover p hp l o (primeCap hp l o (headChain rep) (Nat.dvd_trans dv sub)))⟩

end DoubleFactorial.Odd.Five
#print axioms DoubleFactorial.Odd.Five.high
#print axioms DoubleFactorial.Odd.Five.tail
