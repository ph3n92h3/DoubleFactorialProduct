import OddRoughBlock
import PrimeSharp
import PairBound
import OddFiveSize

/-! The entire part of the index prime to 3 is either 1 or a single prime. -/
namespace DoubleFactorial.Odd.Lucas
open Rank Uniform Units

private theorem bothSides {s F T : Nat} (hs : 1<s) (sq : s*s=F+1) (hit : 3^T ∣ F) :
    2^(3*(T-1))≤F := by
  have e : F=(s-1)*(s+1) := by
    have a := Nat.sub_add_cancel (by omega : 1≤s)
    grind
  rw [e] at hit ⊢
  have o : 3^T≤s+1 := by
    rcases Orders.three.2 (s-1) with dv | co
    · have c := (Orders.three.2 (s+1)).resolve_left (by omega)
      have h := Nat.le_of_dvd (by omega : 0<s-1) ((c.pow_left T).dvd_of_dvd_mul_right hit)
      omega
    exact Nat.le_of_dvd (by omega) ((co.pow_left T).dvd_of_dvd_mul_left hit)
  have h : 3^(T-1)≤s-1 := by
    by_cases a : T=0
    · rw [a]; omega
    rw [show T=T-1+1 by omega,Nat.pow_succ] at o
    omega
  rw [Nat.pow_mul]
  have z := Nat.pow_le_pow_left (by decide : 2^3≤3*3) (T-1)
  rw [Nat.mul_pow] at z
  exact Nat.le_trans z (Nat.mul_le_mul h (by omega))

/-- At one fixed position the whole preserved power of 3 occurs in a
    single neighbour, also after descent. -/
theorem preservedThree {b d i m n u r : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (ad : 3^(total 3 (m::xs)-(d-1)/2) ∣ (b+2*i)*(b+2*i+2))
    (ex : Expansion (b+2*i+1) u n) (dv : r ∣ n) (big : 1<r) (rough : Rough 3 r) :
    2^(3*(total 3 (m::xs)-(d-1)/2-1)*r)<(b+2*i)*(b+2*i+2) := by
  have ob := rep.2.1
  have odd : (b+2*i)*(b+2*i+2)%2=1 := by
    rw [Nat.mul_mod,show (b+2*i)%2=1 by omega,show (b+2*i+2)%2=1 by omega]
  have sq : (b+2*i+1)*(b+2*i+1)=(b+2*i)*(b+2*i+2)+1 := by grind
  obtain ⟨F,s,hs,eq,_,keep,lt⟩ := descendUnit ex (by omega) odd sq big dv rough.avoids
  have k := keep 3 Orders.three (by decide) (by decide) (Nat.le_refl _) _ ad
  rw [Nat.pow_mul _ _ r]
  exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (bothSides hs eq k) _) lt

private theorem smallLength {d t T m : Nat} (hd : 2≤d) (ht : 25≤t)
    (mid : 75*(T-(d-1)/2-1)<2*(t+1)) (mt : m≤6*T+1)
    (w : (t-2)*d≤38*T) (s : m≤128 → (t-2)*d≤18*T) : False := by
  have h0 := Nat.mul_le_mul_left (t-2) hd
  have j := Nat.mul_le_mul_right (d-2) (by omega : 23≤t-2)
  rw [Nat.mul_sub,Nat.mul_sub] at j
  have le : t<100 := by
    apply Nat.lt_of_not_ge
    intro bad
    have a := Nat.mul_le_mul_right (d-2) (by omega : 98≤t-2)
    rw [Nat.mul_sub,Nat.mul_sub] at a
    omega
  have a := s (by omega)
  by_cases e : d=2
  · simp only [e] at mid a; omega
  omega

theorem roughSmall {b d i m n u r : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (lo : 1≤i) (hi : i<d) (ad : 3^(total 3 (m::xs)-(d-1)/2) ∣ (b+2*i)*(b+2*i+2))
    (ex : Expansion (b+2*i+1) u n) (dv : r ∣ n) (rough : Rough 3 r) (bound : m<100000) :
    r<25 := by
  apply Nat.lt_of_not_ge
  intro high
  have ob := rep.2.1
  have ht : 25≤(b+2*d).log2 := by
    apply (Nat.le_log2 (by omega)).mpr
    obtain ⟨hu,D,v,g,e⟩ := ex
    have odd := oddIndex (n:=n) g (by rw [←e]; omega)
    have hn := Nat.le_of_dvd (by omega : 0<n) dv
    have h : 2^25≤X D u v n := Nat.le_trans
      (Nat.pow_le_pow_right (by decide) (by omega : 25≤n))
      (Nat.le_trans (Nat.pow_le_pow_left hu n) (growth _))
    omega
  have z := preservedThree rep ad ex dv (by omega) rough
  have ub : b+2*d<2^((b+2*d).log2+1) :=
    Nat.lt_of_not_ge fun h => Nat.not_succ_le_self _ ((Nat.le_log2 (by omega)).mpr h)
  have y := Nat.mul_le_mul (by omega : b+2*i≤b+2*d) (by omega : b+2*i+2≤b+2*d)
  have v := Nat.lt_trans (Nat.lt_of_lt_of_le z y) (Nat.mul_lt_mul_of_lt_of_lt ub ub)
  rw [← Nat.pow_add] at v
  have k := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp v
  have a := Nat.mul_le_mul_left (3*(total 3 (m::xs)-(d-1)/2-1)) high
  refine smallLength (m:=m) (T:=total 3 (m::xs)) (by omega : 2≤d) ht (by omega) ?_ ?_ ?_
  · have := Mass.index (Five.headChain rep).2.1
    rw [total]; omega
  · exact (Five.sandwich rep (Five.slope (L:=17) (by omega) (by decide) (by decide)) (by omega)).1
  intro l
  exact (Five.sandwich rep (Five.slope (L:=7) l (by decide) (by decide)) (by omega)).1

theorem largeControl (height : PairBound) {b d i m : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) (lo : 1≤i) (hi : i<d) (bd : 100000≤m) :
    13*m≤54*total 3 (m::xs)+60 ∧ 400*d≤m ∧
      (b+2*i)*(b+2*i+2)≤2^(128+1613*m/1000*11) := by
  have k : 13*m≤54*total 3 (m::xs)+60 := by
    have o := (Five.headChain rep).2.1
    have t : m ≤ 6*half (m/3)+1 := by unfold half; omega
    have z : m ≤ 18*half (m/3/3)+7 := by rw [Nat.div_div_eq_div_mul]; unfold half; omega
    have y : m ≤ 54*half (m/3/3/3)+25 := by
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]; unfold half; omega
    rw [total,recEq (by decide : 1<3) m,recEq (by decide : 1<3) (m/3),
      recEq (by decide : 1<3) (m/3/3)]
    omega
  obtain ⟨P,pp,hp,hP⟩ := Primorial.largeCover m (by omega)
  have sub := neighboursDvd (b:=b) lo hi
  rw [rep.2.2.2.2.2] at sub
  have ub := height (b+2*i) P (by have := rep.2.1; omega) pp (fun p pr l odd h =>
    hP p pr l (primeCap pr l odd (Five.headChain rep) (Nat.dvd_trans h sub)))
  have len := (shortBlock rep (by omega)).2
  have sm : 400*d≤m := by
    have l : 16≤m.log2 := (Nat.le_log2 (by omega)).mpr (show 2^16≤m by omega)
    have exp (t : Nat) (lt : 16≤t) : 3200*(t+1)≤2^t := by
      obtain ⟨j,rfl⟩ : ∃ j,t=16+j := ⟨t-16,by omega⟩
      induction j with
      | zero => decide
      | succ j ih => rw [← Nat.add_assoc,Nat.pow_succ]; have := ih (by omega); omega
    have := Nat.le_trans (exp _ l) (Nat.log2_self_le (by omega))
    omega
  refine ⟨k,sm,?_⟩
  have h := Nat.le_trans ub (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 11))
  rw [← Nat.pow_mul,← Nat.pow_add] at h
  exact h

theorem roughLimit (height : PairBound) {b d i m n u r : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) (lo : 1≤i) (hi : i<d)
    (ad : 3^(total 3 (m::xs)-(d-1)/2) ∣ (b+2*i)*(b+2*i+2))
    (ex : Expansion (b+2*i+1) u n) (dv : r ∣ n)
    (rough : Rough 3 r) : r<25 := by
  by_cases bd : m<100000
  · exact roughSmall rep lo hi ad ex dv rough bd
  apply Nat.lt_of_not_ge
  intro high
  obtain ⟨k,sm,ub⟩ := largeControl height rep lo hi (by omega)
  have v := Nat.lt_of_lt_of_le (preservedThree rep ad ex dv (by omega) rough) ub
  have x := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp v
  have budget := Nat.mul_le_mul_left (3*(total 3 (m::xs)-(d-1)/2-1)) high
  omega

def Shape (n : Nat) :=
  ∃ a r, n=3^a*r ∧ (r=1 ∨ PrimeDivisor r ∧ 5≤r ∧ r<25 ∧ r%2=1)

theorem shapeAt (height : PairBound) {b m n u d i : Nat} {xs : List Nat}
    (rep : Represents b d (m::xs)) (lo : 1≤i) (hi : i<d)
    (ad : 3^(total 3 (m::xs)-(d-1)/2) ∣ (b+2*i)*(b+2*i+2))
    (ex : Expansion (b+2*i+1) u n) : Shape n := by
  have ob := rep.2.1
  have odd : ¬2 ∣ n := by
    obtain ⟨_,_,_,g,h⟩ := ex
    exact oddIndex g (by rw [← h]; omega)
  obtain ⟨a,r,e,co⟩ := exactAt Orders.three (by decide) n (by omega)
  have dv : r ∣ n := by rw [e]; exact Nat.dvd_mul_left _ _
  have low (t : Nat) (big : 1<t) (d : t ∣ r) : 5≤t := by
    have z : ¬ 2 ∣ t := fun h => odd (Nat.dvd_trans h (Nat.dvd_trans d dv))
    have q : ¬ 3 ∣ t := fun h => Nat.ne_of_gt (by decide : 1<3) (co.eq_one_of_dvd (Nat.dvd_trans h d))
    omega
  have or' : ¬2 ∣ r := fun h => odd (Nat.dvd_trans h dv)
  have cap := roughLimit height rep lo hi ad ex dv (fun q _ l d => Nat.lt_of_lt_of_le (by decide) (low q l d))
  refine ⟨a,r,e,?_⟩
  by_cases b : r=1
  · exact .inl b
  refine .inr ⟨Orders.byFactors (by omega) ?_,low _ (by omega) (Nat.dvd_refl _),cap,by omega⟩
  intro x y z h l
  have t := Nat.mul_le_mul (low x h ⟨y,z⟩) (low y l ⟨x,by rw [Nat.mul_comm]; exact z⟩)
  omega

theorem indexShape (height : PairBound) {b m n u : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (ex : Expansion (b+3) u n) : Shape n := by
  obtain ⟨i,l,h,a⟩ := adjacent rep
  rw [show i=1 by omega] at a
  exact shapeAt height rep (by decide : 1≤1) (by decide) a ex

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.indexShape
#print axioms DoubleFactorial.Odd.Lucas.preservedThree
#print axioms DoubleFactorial.Odd.Lucas.roughLimit
