import OddFrobenius

/-! A prime power dividing the Pell index forces congruences modulo the
    whole power. At a repeated cubic step both signed factors contribute. -/
namespace DoubleFactorial.Odd.Lucas
open Units Rank Uniform Orders

theorem thirteen : PrimeDivisor 13 := by
  apply byFactors (by decide)
  intro u v eq a b
  have low : ∀ y z : Nat, 13=y*z → 1<y → 4≤y := by
    intro y z l h
    by_cases t : y=2
    · rw [t] at l; omega
    by_cases t : y=3
    · rw [t] at l; omega
    omega
  have := Nat.mul_le_mul (low u v eq a) (low v u (by rw [Nat.mul_comm]; exact eq) b)
  omega

private theorem link {i : Nat} (o : ¬2 ∣ i) (h : 3^i%13=1) : 3^i%7=6 := by
  have d : 3 ∣ i := by
    apply exactOrder (by decide : 1<13) (by decide : 0<3) (by decide) _ h
    intro k l f
    have c := (three.2 k).resolve_left fun t =>
      (by decide : 3^(3/3)%13≠1) (f 3 t (by decide))
    exact c.symm.eq_one_of_dvd l
  obtain ⟨k,rfl⟩ := d
  have t := parityPow (by decide : 1<7) (by decide : (3^3)^2%7=1) k
  rw [Nat.pow_mul, t,ite_eq_right (by omega)]

private theorem divides {q a b : Nat} (qr : PrimeDivisor q) (h : q ∣ a*b) :
    q ∣ a ∨ q ∣ b := (qr.2 a).imp_right fun c => c.dvd_of_dvd_mul_left h

private theorem pieces {q a b : Nat} (qr : PrimeDivisor q) (h : q ∣ a*(b*b)) :
    q ∣ a ∨ q ∣ b := (divides qr h).imp_right fun d => (divides qr d).elim id id

private theorem noPure {u : Nat} (hu : 1<u) (ev : 2 ∣ u)
    (h7 : 7 ∣ ((u-1)*((2*u+1)*(2*u+1)))*((u+1)*((2*u-1)*(2*u-1))))
    (h13 : 13 ∣ ((u-1)*((2*u+1)*(2*u+1)))*((u+1)*((2*u-1)*(2*u-1)))) :
    ∀ k, 2*u+1≠3^k ∧ 2*u-1≠3^k := by
  have g := (divides seven h7).imp (pieces seven) (pieces seven)
  have f := (divides thirteen h13).imp (pieces thirteen) (pieces thirteen)
  clear h7 h13
  intro k
  have v := parityPow (by decide : 1<4) (by decide : 3^2%4=1) k
  have cp : (3^k)^3%13=1 := by
    rw [Nat.pow_right_comm,Nat.pow_mod,show 3^3%13=1 by decide,Nat.one_pow]
  rw [Nat.pow_mod] at cp
  constructor
  · intro e
    have h : 3^k%13=3 := by
      have choices : 3^k%13=0 ∨ 3^k%13=3 ∨ 3^k%13=12 ∨ 3^k%13=2 := by omega
      rcases choices with h|h|h|h <;> rw [h] at cp <;> first | contradiction | exact h
    cases k with
    | zero => contradiction
    | succ k =>
      have a : 3^k%13=1 := by
        rw [Nat.pow_succ] at h
        omega
      have odd : ¬2 ∣ k := by split at v <;> omega
      have j := link odd a
      rw [Nat.pow_succ] at e
      omega
  · intro e
    have h : 3^k%13=1 := by
      have choices : 3^k%13=0 ∨ 3^k%13=1 ∨ 3^k%13=10 ∨ 3^k%13=11 := by omega
      rcases choices with h|h|h|h <;> rw [h] at cp <;> first | contradiction | exact h
    have odd : ¬2 ∣ k := by split at v <;> omega
    have := link odd h
    omega

private theorem notPureFresh {F u a : Nat} (g : UnitEq F u 1) (oa : a%2=1)
    (dv : a ∣ Y F u 1 3) (h : ∀ k, a≠3^k) : Fresh F a := by
  obtain ⟨k,r,e,c⟩ := exactAt three (by decide) a (by omega)
  have d : r ∣ a := ⟨_,by rw [e,Nat.mul_comm]⟩
  apply Classical.byContradiction
  intro bad
  have l : r ∣ 1 := by
    apply dividesOfOrders (oddOfDvd d oa)
    intro q big qr oq
    rcases qr.2 r with hit|co
    · have z := Nat.dvd_trans hit d
      have f : q ∣ F := Classical.byContradiction fun b => bad ⟨q,qr,big,oq,z,b⟩
      have t := common three qr big g f (Nat.dvd_trans z dv)
      subst q
      have := c.eq_one_of_dvd hit
      contradiction
    exact ⟨0,⟨r,by simp,co⟩,by simp⟩
  rw [Nat.dvd_one.mp l,Nat.mul_one] at e
  exact h k e

theorem cubicWitness {a F u : Nat} (g : UnitEq F u 1) (hu : 1<u)
    (oa : a%2=1) (x : X F u 1 3=a+1)
    (dv : df 13 ∣ a*(a+2) ∨ (2<u ∧ ¬9 ∣ Y F u 1 3)) :
    Witness F u 3 a (a*(a+2)) ∧ Witness F u 3 (a+2) (a*(a+2)) := by
  have m := g
  simp only [UnitEq,Nat.mul_one] at m
  have ex : X F u 1 3=u*(u*u+3*F) := by simp [X,power]; grind
  have ev : 2 ∣ u := by
    have oddF : F%2=1 := by
      have z := norm g 3
      unfold UnitEq at z
      rw [x] at z
      by_cases h : 2 ∣ F
      · have := Nat.dvd_mul_right_of_dvd h (Y F u 1 3*Y F u 1 3)
        have := Nat.dvd_mul_right_of_dvd (by omega : 2 ∣ a+1) (a+1)
        omega
      omega
    have l := congrArg (fun z => z%2) m
    change u*u%2=(F+1)%2 at l
    rw [Nat.mul_mod] at l
    by_cases h : u%2=1
    · rw [h] at l; omega
    omega
  have e1 : (u-1)*((2*u+1)*(2*u+1))=a := by
    have a1 := congrArg (fun z => u*z) m
    have y : u-1+1=u := by omega
    rw [ex] at x
    grind
  have e2 : (u+1)*((2*u-1)*(2*u-1))=a+2 := by
    have a1 := congrArg (fun z => u*z) m
    have y : 2*u-1+1=2*u := by omega
    rw [ex] at x
    grind
  have ey : Y F u 1 3=(2*u+1)*(2*u-1) := by
    have y : 2*u-1+1=2*u := by omega
    simp [Y,power]
    grind
  have no : ∀ k, 2*u+1≠3^k ∧ 2*u-1≠3^k := by
    rcases dv with dv | ⟨large,miss⟩
    · have d7 := Nat.dvd_trans (by decide : 7 ∣ df 13) dv
      have d13 := Nat.dvd_trans (by decide : 13 ∣ df 13) dv
      exact noPure hu ev (by rw [e1,e2]; exact d7) (by rw [e1,e2]; exact d13)
    intro k
    by_cases hk : 2≤k
    · have h := Nat.pow_dvd_pow 3 hk
      rw [ey] at miss
      constructor
      · intro e; rw [←e] at h; exact miss (Nat.dvd_mul_right_of_dvd h _)
      intro e; rw [←e] at h; exact miss (Nat.dvd_mul_left_of_dvd h _)
    have := Nat.pow_le_pow_right (by decide : 0<3) (by omega : k≤1)
    omega
  have pos := Nat.mul_pos (show 0<a by omega) (show 0<a+2 by omega)
  have eq : a*(a+2)=F*(Y F u 1 3*Y F u 1 3) := by
    have := norm g 3
    unfold UnitEq at this
    rw [x] at this
    grind
  constructor
  · have l : 2*u+1 ∣ Y F u 1 3 := by rw [ey]; exact Nat.dvd_mul_right _ _
    have t := notPureFresh g (by omega) l (fun k => (no k).1)
    obtain ⟨p,e,pr,big,odd,h,rest⟩ := upgrade g three t l pos eq
    exact ⟨p,e,pr,big,odd,by rw [← e1]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h _) _,rest⟩
  · have l : 2*u-1 ∣ Y F u 1 3 := by rw [ey]; exact Nat.dvd_mul_left _ _
    have t := notPureFresh g (by omega) l (fun k => (no k).2)
    obtain ⟨p,e,pr,big,odd,h,rest⟩ := upgrade g three t l pos eq
    exact ⟨p,e,pr,big,odd,by rw [← e2]; exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h _) _,rest⟩


theorem powerRank {A x p k q : Nat} (qr : PrimeDivisor q)
    (fresh : ¬q ∣ A*(Y A x 1 (p^k)*Y A x 1 (p^k)))
    (order : ∀ j, q ∣ Y (A*(Y A x 1 (p^k)*Y A x 1 (p^k))) (X A x 1 (p^k)) 1 j ↔ p ∣ j)
    (j : Nat) : q ∣ Y A x 1 j ↔ p^(k+1) ∣ j := by
  let t := Y A x 1 (p^k)
  have co : q.Coprime t :=
    (qr.2 t).resolve_left fun h => fresh (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd h _) _)
  have atMult (z : Nat) : q ∣ Y A x 1 (p^k*z) ↔ p ∣ z := by
    rw [(compose ..).2,(normalize ..).2]
    exact ⟨fun h => (order _).mp (co.dvd_of_dvd_mul_left h),
      fun h => Nat.dvd_mul_left_of_dvd ((order _).mpr h) _⟩
  constructor
  · intro hit
    have lift (i : Nat) (le : i≤k+1) : p^i ∣ j := by
      induction i with
      | zero => simp
      | succ i ih =>
        obtain ⟨r,er⟩ := ih (by omega)
        obtain ⟨c,ec⟩ := Nat.pow_dvd_pow p (by omega : i≤k)
        have eq : j*c=p^k*r := by rw [er,ec,Nat.mul_right_comm]
        have dv := divMult hit c
        rw [eq] at dv
        rw [Nat.pow_succ,er]
        exact Nat.mul_dvd_mul (Nat.dvd_refl _) ((atMult _).mp dv)
    exact lift _ (Nat.le_refl _)
  rintro ⟨c,rfl⟩
  rw [Nat.pow_succ,Nat.mul_assoc]
  exact (atMult _).mpr (Nat.dvd_mul_right _ _)

theorem Witness.liftPower {A x p k z w : Nat}
    (hit : Witness (A*(Y A x 1 (p^k)*Y A x 1 (p^k))) (X A x 1 (p^k)) p z w) :
    Witness A x (p^(k+1)) z w := by
  obtain ⟨q,e,qr,big,oq,dv,miss,order,pe,ex⟩ := hit
  exact ⟨q,e,qr,big,oq,dv,fun d => miss (Nat.dvd_mul_right_of_dvd d _),
    powerRank qr miss order,pe,ex⟩

private theorem cubicY {A x : Nat} (g : UnitEq A x 1) : Y A x 1 3=4*A+3 := by
  simp only [UnitEq,Nat.mul_one] at g
  simp [Y,power]; grind

private theorem atCube {A x j : Nat} (g : UnitEq A x 1) (h : 3 ∣ j) :
    ¬9 ∣ Y (A*(Y A x 1 j*Y A x 1 j)) (X A x 1 j) 1 3 := by
  obtain ⟨i,rfl⟩ := h
  rw [Nat.mul_comm 3,(compose ..).2,(normalize A (X A x 1 i) (Y A x 1 i) 3).2,
    (compose ..).1,(normalize A (X A x 1 i) (Y A x 1 i) 3).1]
  let B := A*(Y A x 1 i*Y A x 1 i)
  let y := X A x 1 i
  have hB : UnitEq B y 1 := by simpa [UnitEq,B,y] using norm g i
  have eq : A*(Y A x 1 i*Y B y 1 3*(Y A x 1 i*Y B y 1 3)) =
      B*(Y B y 1 3*Y B y 1 3) := by unfold B; ac_rfl
  rw [eq]
  have ht : UnitEq (B*(Y B y 1 3*Y B y 1 3)) (X B y 1 3) 1 := by
    simpa [UnitEq] using norm hB 3
  rw [cubicY ht,cubicY hB]
  intro bad
  have div : 3 ∣ B*((4*B+3)*(4*B+3)) := by omega
  have db : 3 ∣ B := by
    rcases Orders.three.2 B with a|c
    · exact a
    have d := c.dvd_of_dvd_mul_left div
    rcases Orders.three.2 (4*B+3) with a|cc
    · omega
    have := cc.dvd_of_dvd_mul_left d
    omega
  have pow := Nat.dvd_mul_left_of_dvd
    (Nat.mul_dvd_mul (by omega : 3 ∣ 4*B+3) (by omega : 3 ∣ 4*B+3)) B
  omega

/-- The conclusion includes both endpoints when p ≥ 5, when the step is
    repeated, or when the adjacent product contains 13!!. -/
theorem stepPower {A x a p k : Nat} (g : UnitEq A x 1) (hx : 1<x)
    (pr : PrimeDivisor p) (big : 1<p) (op : p%2=1)
    (oa : a%2=1) (eq : X A x 1 (p^(k+1))=a+1) :
    let w := a*(a+2)
    let l := Witness A x (p^(k+1)) a w
    let r := Witness A x (p^(k+1)) (a+2) w
    (l ∨ r) ∧ (5≤p ∨ 0<k ∨ df 13 ∣ w → l ∧ r) := by
  let t := Y A x 1 (p^k)
  let s := X A x 1 (p^k)
  let F := A*(t*t)
  have gs : UnitEq F s 1 := by simpa [UnitEq,F,s,t] using norm g (p^k)
  have pos : 0<p^k := Nat.pow_pos pr.1
  have hs : 1<s := Nat.lt_of_lt_of_le (Nat.one_lt_pow (by omega) hx) (growth _)
  have e : X F s 1 p=a+1 := by
    rw [Nat.pow_succ,(compose ..).1,(normalize A _ _ p).1] at eq
    exact eq
  obtain ⟨one,both⟩ := adjacentPrime gs hs pr big op oa e
  refine ⟨one.imp Witness.liftPower Witness.liftPower,?_⟩
  intro choice
  suffices Witness F s p a (a*(a+2)) ∧ Witness F s p (a+2) (a*(a+2)) from
    ⟨Witness.liftPower this.1,Witness.liftPower this.2⟩
  by_cases hi : 5≤p
  · exact both hi
  have ep : p=3 := by omega
  subst p
  apply cubicWitness gs hs oa e
  rcases choice with h | h | h
  · omega
  · right
    have a1 : 3≤3^k := Nat.pow_le_pow_right (by decide : 0<3) h
    have a2 := Nat.pow_le_pow_left (show 2≤x by omega) (3^k)
    have a3 := Nat.pow_le_pow_right (by decide : 0<2) a1
    have a4 : x^(3^k)≤s := growth _
    have dv : 3 ∣ 3^k := Nat.pow_dvd_pow 3 (show 1≤k from h)
    exact ⟨by omega,atCube g dv⟩
  exact .inl h


end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.stepPower
