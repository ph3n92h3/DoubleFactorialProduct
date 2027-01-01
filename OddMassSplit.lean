import OddBoth

/-! A size obstruction from combining all valuations, with no assumptions on
    how primes are distributed between the two neighbours. -/
namespace DoubleFactorial.Odd.Lucas
open Units Rank Uniform

private theorem scale {F u : Nat} (g : UnitEq F u 1) (hu : 1<u) (n : Nat) :
    (2*u-1)^n ≤ Y F u 1 (n+1) := by
  have compare : ∀ i, (u-1)*Y F u 1 i ≤ X F u 1 i := by
    intro i
    induction i with
    | zero => simp [X,Y,power]
    | succ i ih =>
      have diff : (u-1)*u≤F := by
        simp only [UnitEq,Nat.mul_one] at g
        rw [Nat.sub_mul,Nat.one_mul]
        omega
      rw [stepX,stepY,Nat.one_mul,Nat.mul_one,Nat.mul_add,← Nat.mul_assoc (u-1) u]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ diff)
  induction n with
  | zero => simp [Y,power]
  | succ n ih =>
    rw [Nat.pow_succ',stepY F u 1 (n+1),Nat.one_mul]
    apply Nat.le_trans (Nat.mul_le_mul_left _ ih)
    rw [show 2*u-1=u-1+u by omega,Nat.add_mul]
    exact Nat.add_le_add_right (compare _) _

private theorem largeScale {u r : Nat} (hu : 4≤u) (hr : 5≤r) :
    u^2*r^3 < (2*u-1)^(r-1) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases s : r<5
    · rw [show r=4 by omega]
      have h : 3*u^2≤(2*u-1)^2 := by
        have a : u+u+u+u≤u*u := by
          have := Nat.mul_le_mul_right u hu
          omega
        have b : 2*u-1+1=2*u := by omega
        have c := congrArg (fun x => x*x) b
        rw [Nat.pow_two,Nat.pow_two]
        change (2*u-1+1)*(2*u-1+1)=2*u*(2*u) at c
        rw [Nat.succ_mul (2*u-1),Nat.mul_succ (2*u-1),Nat.mul_mul_mul_comm 2 u] at c
        omega
      have p : 16≤u^2 := Nat.pow_le_pow_left hu 2
      have z := Nat.mul_le_mul_left (u^2) p
      have e := Nat.mul_le_mul h h
      rw [Nat.mul_mul_mul_comm 3,← Nat.pow_add (2*u-1)] at e
      rw [show 4+1-1=2+2 by decide]
      omega
    have k : (r+1)^3≤(2*u-1)*r^3 := by
      have e := Nat.pow_le_pow_left (show 2*(r+1)≤3*r by omega) 3
      rw [Nat.mul_pow,Nat.mul_pow] at e
      have := Nat.mul_le_mul_right (r^3) (show 4≤2*u-1 by omega)
      omega
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ k)
    rw [Nat.mul_left_comm,show r+1-1=r-1+1 by omega,show (2*u-1)^(r-1+1)=(2*u-1)*(2*u-1)^(r-1) from Nat.pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by omega : 0<2*u-1)

private theorem huge {F u p : Nat} (g : UnitEq F u 1) (hu : 1<u)
    (hp : 5≤p) (odd : F%2=1) (dv : p ∣ F) :
    F*p^3<Y F u 1 p := by
  have e := g
  simp only [UnitEq,Nat.mul_one] at e
  have h : 4≤u := by
    have l := Nat.le_of_dvd (by omega : 0<F) dv
    by_cases t : u=2
    · rw [t] at e; omega
    by_cases t : u=3
    · rw [t] at e; omega
    omega
  have s := scale g hu (p-1)
  rw [Nat.sub_add_cancel (by omega : 1≤p)] at s
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (show F≤u^2 by rw [Nat.pow_two]; omega))
    (Nat.lt_of_lt_of_le (largeScale h hp) s)

theorem retainedOrder {F u p q a : Nat} (g : UnitEq F u 1)
    (pr : PrimeDivisor p) (qr : PrimeDivisor q) (hq : 1<q)
    (df : q ∣ F) (safe : q=p → 5≤p)
    (dv : q^a ∣ F*(Y F u 1 p*Y F u 1 p)) :
    q^a ∣ F*(if p ∣ F ∧ 5≤p then p^2 else 1) := by
  rcases qr.2 (Y F u 1 p) with ⟨z,f⟩|c
  · have qp := common pr qr hq g df (show q ∣ Y F u 1 p from ⟨z,f⟩)
    have big := safe qp
    subst q
    have cz := (pr.2 z).resolve_left (fun d => notSquare pr big g df
      (show p*p ∣ Y F u 1 p by rw [f]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) d))
    rw [f,Nat.mul_mul_mul_comm p z,← Nat.mul_assoc] at dv
    rw [ite_eq_left (show p ∣ F ∧ 5≤p from ⟨df,big⟩),Nat.pow_two]
    exact ((cz.mul_right cz).pow_left _).dvd_of_dvd_mul_right dv
  exact Nat.dvd_mul_right_of_dvd (((c.mul_right c).pow_left _).dvd_of_dvd_mul_right dv) _

/-- If q occurs to odd order, it already belongs to the preceding pair.
    The only possible overlap with the quotient occurs at the index p. -/
private theorem oldPart {F u p w h : Nat} (g : UnitEq F u 1)
    (pr : PrimeDivisor p) (hp : 3≤p) (op : p%2=1)
    (eq : w=F*(Y F u 1 p*Y F u 1 p)) (ow : w%2=1)
    (dh : h ∣ w) (miss : ¬3 ∣ h)
    (orders : ∀ q, PrimeDivisor q → 1<q → q%2=1 → q ∣ h → ∃ j, Exact q (2*j+1) w) :
    h ∣ F*(if p ∣ F ∧ 5≤p then p^2 else 1) := by
  let t := Y F u 1 p
  have pt : 0<t := by
    by_cases z : t=0
    · change w=F*(t*t) at eq
      rw [z,Nat.zero_mul,Nat.mul_zero] at eq; omega
    omega
  have odd := oddOfDvd dh ow
  apply dividesOfOrders odd
  intro q hq qr oq
  obtain ⟨a,v⟩ := exactAt qr hq h (by omega)
  have dv := Nat.dvd_trans ((v.iff hq).mpr (Nat.le_refl _)) dh
  refine ⟨a,v,?_⟩
  by_cases hit : q ∣ h
  · have df : q ∣ F := by
      by_cases d : q ∣ F
      · exact d
      have vx : Exact q 0 F := ⟨F,by simp,(qr.2 _).resolve_left d⟩
      obtain ⟨j,k⟩ := orders q qr hq oq hit
      obtain ⟨e,r⟩ := exactAt qr hq t pt
      have l : Exact q (2*e) w := by
        rw [eq,← Nat.pow_two,← Nat.zero_add (2*e)]
        exact vx.mul (r.pow 2)
      have x := (l.iff hq).mp ((k.iff hq).mpr (Nat.le_refl _))
      have y := (k.iff hq).mp ((l.iff hq).mpr (Nat.le_refl _))
      omega
    apply retainedOrder g pr qr hq df _ (by rwa [←eq])
    intro qp; subst q
    by_cases b : p=3
    · rw [b] at hit; contradiction
    omega
  · have z : a=0 := by
      apply Nat.eq_zero_of_not_pos
      intro l
      exact hit (by simpa using (v.iff hq).mpr (show 1≤a from l))
    rw [z,Nat.pow_zero]; exact Nat.one_dvd _

theorem cube {F u p w h : Nat} (g : UnitEq F u 1) (hu : 1<u)
    (pr : PrimeDivisor p) (hp : 3≤p) (op : p%2=1)
    (eq : w=F*(Y F u 1 p*Y F u 1 p)) (ow : w%2=1)
    (dh : h ∣ w) (miss : ¬3 ∣ h)
    (orders : ∀ q, PrimeDivisor q → 1<q → q%2=1 → q ∣ h → ∃ j, Exact q (2*j+1) w) :
    h^3<w := by
  have oddF := oddOfDvd (show F ∣ w from ⟨_,eq⟩) ow
  have pos : 0<F := by omega
  let z := if p ∣ F ∧ 5≤p then p else 1
  have cap : h≤F*z^2 := by
    apply Nat.le_of_dvd
    · apply Nat.mul_pos pos
      apply Nat.pow_pos
      unfold z; split <;> omega
    have d := oldPart g pr hp op eq ow dh miss orders
    unfold z
    by_cases hits : p ∣ F ∧ 5≤p
    · rw [ite_eq_left hits] at d ⊢
      exact d
    · rw [ite_eq_right hits] at d ⊢
      rw [Nat.one_pow]
      exact d
  have height : F*z^3 < Y F u 1 p := by
    unfold z
    split
    next h => exact huge g hu h.2 oddF h.1
    next _ =>
      rw [Nat.one_pow,Nat.mul_one]
      have s := scale g hu (p-1)
      rw [Nat.sub_add_cancel (by omega : 1≤p)] at s
      have h := Nat.pow_le_pow_left (show u≤2*u-1 by omega) 2
      have b := Nat.pow_le_pow_right (by omega : 0<2*u-1) (by omega : 2≤p-1)
      simp only [UnitEq,Nat.mul_one] at g
      rw [Nat.pow_two u] at h
      omega
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left cap 3)
  have id : (F*z^2)^3=F*((F*z^3)*(F*z^3)) := by
    rw [Nat.mul_pow,← Nat.pow_mul,show 2*3=3+3 by decide,Nat.pow_add,Nat.pow_succ F 2,
      Nat.pow_two]; ac_rfl
  rw [id,eq]
  apply Nat.mul_lt_mul_of_pos_left _ pos
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt height))
    (Nat.mul_lt_mul_of_pos_left height (by omega))

/-- A divisor formed from any selection of primes other than 3 having odd
    total valuation. The divisor may include their *full* powers. -/
def OddMass (h : Nat) (ys : List Nat) :=
  h ∣ value ys ∧ ¬3 ∣ h ∧
  ∀ q, PrimeDivisor q → 1<q → q%2=1 → q ∣ h → total q ys%2=1

theorem localFirst {x w n u h : Nat} (exp : Expansion x u n)
    (ev : 2 ∣ x) (square : x*x=w+1) (ow : w%2=1) (dh : h ∣ w) (miss : ¬3 ∣ h)
    (large : w≤h^3)
    (orders : ∀ q, PrimeDivisor q → 1<q → q%2=1 → q ∣ h → ∃ j, Exact q (2*j+1) w) :
    n=1 := by
  obtain ⟨hu,D,v,g,ex⟩ := exp
  have odd := oddIndex (n:=n) g (by rw [← ex]; omega)
  by_cases z : n=1
  · exact z
  obtain ⟨p,hp,pr,k,rfl⟩ := indexPrime (n:=n) (by omega) (by omega)
  have op : p%2=1 := by
    by_cases d : 2 ∣ p
    · exact False.elim (odd (Nat.dvd_mul_right_of_dvd d k))
    omega
  have pk : 0<k := by
    by_cases t : k=0
    · rw [t,Nat.mul_zero] at odd; omega
    omega
  let s := X D u v k
  let t := Y D u v k
  let F := D*(t*t)
  have gs : UnitEq F s 1 := by
    unfold UnitEq F
    rw [Nat.one_mul,Nat.mul_one]
    exact norm g _
  have hs : 1<s := Nat.lt_of_lt_of_le (Nat.one_lt_pow (by omega) hu) (growth k)
  have eq : X F s 1 p = x := by
    rw [ex,Nat.mul_comm p,(compose ..).1]
    exact (normalize D s t p).1.symm
  have w := norm gs p
  unfold UnitEq at w
  rw [eq,square] at w
  apply False.elim
  apply Nat.not_lt_of_ge large
  exact cube gs hs pr hp op (Nat.add_right_cancel w) ow dh miss orders

theorem largeMassFirst {b n u h : Nat} {ys : List Nat} (rep : Represents b 2 ys)
    (exp : Expansion (b+3) u n) (mass : OddMass h ys) (large : value ys≤h^3) : n=1 := by
  have ob := rep.2.1
  have ow := block_parity b 1
  rw [rep.2.2.2.2.2,ob] at ow
  apply localFirst exp (by omega) (pairSquare rep) ow mass.1 mass.2.1 large
  intro q qr big oq dv
  have := mass.2.2 q qr big oq dv
  refine ⟨total q ys/2,?_⟩
  rw [show 2*(total q ys/2)+1=total q ys by omega]
  exact valueExact qr oq big rep.2.2.2.2.1

theorem largeMassFundamental {b D y h : Nat} {ys : List Nat} (rep : Represents b 2 ys)
    (eq : value ys=D*(y*y)) (mass : OddMass h ys) (large : value ys≤h^3) :
    FundamentalAt D (b+3) :=
  fundamentalOfFirst rep eq (fun _ _ e => largeMassFirst rep e mass large)

/-- Simultaneous necessary conditions on the two sides and on *all* the
    odd-order primes, in any square class with a smaller unit. -/
theorem simultaneous {b D y : Nat} {ys : List Nat}
    (rep : Represents b 2 ys) (dv : df 13 ∣ value ys)
    (eq : value ys=D*(y*y)) (lower : ¬FundamentalAt D (b+3)) :
    (EvenAt (b+2) ys ∧ EvenAt (b+4) ys) ∧ ∀ h, OddMass h ys → h^3<value ys := by
  constructor
  · exact Classical.byContradiction (fun miss => lower (sparseFundamental rep dv eq miss))
  · intro h mass
    exact Nat.lt_of_not_ge (fun large => lower (largeMassFundamental rep eq mass large))

theorem movingMass {b m D y A h : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (eq : value (m::xs)=D*(y*y))
    (mass : OddMass h (m::xs)) (big : 2*3^(16*A)≤m) (low : D≤A*m) :
    h^3<value (m::xs) := by
  apply Nat.lt_of_not_ge
  intro large
  exact Nat.not_le_of_lt (superlinear rep (largeMassFundamental rep eq mass large) big) low

theorem unitMass {b m D y A s t h : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (eq : value (m::xs)=D*(y*y))
    (mass : OddMass h (m::xs)) (free : ∀ a, 1<a → ¬a*a ∣ D)
    (big : 4^(2*(m*A))≤value (m::xs)) (g : UnitEq D s t) (pt : 0<t) (low : s≤D^A) :
    h^3<value (m::xs) := by
  apply Nat.lt_of_not_ge
  intro large
  exact Nat.not_le_of_lt (noSmallUnit rep (largeMassFundamental rep eq mass large) free big g pt) low

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.simultaneous
#print axioms DoubleFactorial.Odd.Lucas.unitMass
#print axioms DoubleFactorial.Odd.Lucas.movingMass
