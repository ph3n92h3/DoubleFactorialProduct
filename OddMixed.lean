import OddMixedHeight

/-! Primitive divisors on both sides of a mixed Pell index.
    In a pair the preceding 3-free bound makes this the only composite
    case left after the prime-power test. -/
namespace DoubleFactorial.Odd.Lucas
open Units Rank Uniform

private theorem fullRank {A x q n p K J : Nat} (g : UnitEq A x 1) (qr : PrimeDivisor q)
    (big : 1<q) (hp : 5≤p) (odd : n%2=1) (en : n=K*p) (ej : n=J*3)
    (only : ∀ r, PrimeDivisor r → 1<r → r ∣ n → r=3 ∨ r=p)
    (left : ¬q ∣ Prev A x K) (right : ¬q ∣ Prev A x J)
    (hit : q ∣ Y A x 1 n) (j : Nat) : q ∣ Y A x 1 j ↔ n ∣ j := by
  constructor
  · intro h
    have l := divGcd g qr big hit h
    let t := Nat.gcd n j
    obtain ⟨r,e⟩ : t ∣ n := Nat.gcd_dvd_left n j
    have ro := oddOfDvd (show r ∣ n by rw [e]; exact Nat.dvd_mul_left _ _) odd
    by_cases z : r=1
    · rw [z,Nat.mul_one] at e
      exact e.symm ▸ Nat.gcd_dvd_right n j
    obtain ⟨v,b,pr,d⟩ := indexPrime ro (by omega)
    have dn := Nat.dvd_trans d (show r ∣ n by rw [e]; exact Nat.dvd_mul_left _ _)
    obtain ⟨s,es⟩ := d
    have ew : n=t*s*v := by rw [e,es,Nat.mul_comm v s,Nat.mul_assoc]
    rcases only v pr (by omega) dn with f|f
    · rw [f,ej] at ew
      have w := Nat.eq_of_mul_eq_mul_right (by decide : 0<3) ew
      exact False.elim (right (by
        rw [w]
        exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (divMult l s) _) _))
    rw [f,en] at ew
    have w := Nat.eq_of_mul_eq_mul_right (by omega : 0<p) ew
    exact False.elim (left (by
      rw [w]
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (divMult l s) _) _))
  rintro ⟨y,rfl⟩
  exact divMult hit y

private theorem work {A x j l n w : Nat} (g : UnitEq A x 1) (f : n=j*l)
    (eq : X A x 1 n*X A x 1 n=w+1) :
    w=Prev A x j*(Y (Prev A x j) (X A x 1 j) 1 l*Y (Prev A x j) (X A x 1 j) 1 l) := by
  rw [f,iterateX] at eq
  exact Nat.add_right_cancel (eq.symm.trans (norm (prevEq g j) l))

private theorem third {B y q e : Nat} (g : UnitEq B y 1) (qr : PrimeDivisor q)
    (hq : 1<q) (high : 5≤q) (b : q ∣ B)
    (dv : q^e ∣ B*(Y B y 1 3*Y B y 1 3)) : q^e ∣ B := by
  simpa only [show ¬(3 ∣ B ∧ 5≤3) by omega,ite_false,Nat.mul_one] using
    retainedOrder g Orders.three qr hq b (by omega) dv

theorem mixedWitness {A x n p K J z w : Nat}
    (g : UnitEq A x 1) (hx : 1<x) (pr : PrimeDivisor p) (hp : 5≤p) (op : p%2=1)
    (odd : n%2=1) (en : n=K*p) (ej : n=J*3) (hk : 3≤K) (hj : 3≤J)
    (only : ∀ r, PrimeDivisor r → 1<r → r ∣ n → r=3 ∨ r=p)
    (side : X A x 1 n=z+1 ∨ X A x 1 n+1=z)
    (sq : X A x 1 n*X A x 1 n=w+1) (pw : 0<w)
    (oz : z%2=1) (dz : z ∣ w) : Witness A x n z w := by
  let C := Prev A x K
  let B := Prev A x J
  have gK := prevEq g K
  have gJ := prevEq g J
  have wp := work g en sq
  have wt := work g ej sq
  have want : ∃ q, PrimeDivisor q ∧ 1<q ∧ q ∣ z ∧ ¬q ∣ C ∧ ¬q ∣ B := by
    apply Classical.byContradiction
    intro no
    have old : z ∣ (C*p^2)*Nat.gcd z B := by
      apply dividesOfAllOrders (by omega)
      intro q big qr d
      obtain ⟨e,h⟩ := exactAt qr big z (by omega)
      have vd := (h.iff big).mpr (Nat.le_refl _)
      have vw := Nat.dvd_trans vd dz
      refine ⟨e,h,?_⟩
      by_cases c : q ∣ C
      · apply Nat.dvd_mul_right_of_dvd
        have r := retainedOrder gK pr qr big c (by omega) (a:=e) (by rwa [←wp])
        apply Nat.dvd_trans r
        apply Nat.mul_dvd_mul (Nat.dvd_refl _)
        split
        · exact Nat.dvd_refl _
        exact Nat.one_dvd _
      have b : q ∣ B := Classical.byContradiction (fun v => no ⟨q,qr,big,d,c,v⟩)
      have dy : q ∣ Y (Prev A x K) (X A x 1 K) 1 p := by
        have t := Nat.dvd_trans d dz
        rw [wp] at t
        have y := ((qr.2 _).resolve_left c).dvd_of_dvd_mul_left t
        rcases qr.2 (Y (Prev A x K) (X A x 1 K) 1 p) with r|co
        · exact r
        exact co.dvd_of_dvd_mul_left y
      have size := rankSize gK qr big (oddOfDvd d oz) c op (rank gK qr big pr dy)
      have hq : 5≤q := by omega
      apply Nat.dvd_mul_left_of_dvd
      apply Nat.dvd_gcd vd
      exact third gJ qr big hq b (by rwa [← wt])
    have gy : 3≤X A x 1 J := by
      have a := Nat.pow_le_pow_right (by decide : 0<2) hj
      exact Nat.le_trans (by decide : 3≤2^3) (Nat.le_trans a
        (Nat.le_trans (Nat.pow_le_pow_left hx J) (growth _)))
    have up : Nat.gcd z B ^ 3 ≤ z := cubicGcd gJ gy (by rw [ej,iterateX] at side; exact side)
    have cost : (C*p^2)^3<z^2 := oldPrimeBudget g hx hk hp (by rw [←en]; omega)
    have pc : 0<C := by
      by_cases h : C=0
      · unfold C at h; rw [h,Nat.zero_mul] at wp; omega
      omega
    have pos : 0<Nat.gcd z B := Nat.gcd_pos_of_pos_left _ (by omega)
    have cmp := Nat.pow_le_pow_left (Nat.le_of_dvd
      (Nat.mul_pos (Nat.mul_pos pc (Nat.pow_pos pr.1)) pos) old) 3
    rw [Nat.mul_pow] at cmp
    have zlt := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right cost (Nat.pow_pos pos))
      (Nat.mul_le_mul_left _ up)
    rw [←Nat.pow_succ] at zlt
    exact Nat.not_lt_of_ge cmp zlt
  obtain ⟨q,qr,big,d,c,v⟩ := want
  have na : ¬q ∣ A := fun h => c (Nat.dvd_mul_right_of_dvd h _)
  have eq : w=A*(Y A x 1 n*Y A x 1 n) := Nat.add_right_cancel (sq.symm.trans (norm g n))
  have h : q ∣ Y A x 1 n := by
    have t := Nat.dvd_trans d dz
    rw [eq] at t
    have y := ((qr.2 _).resolve_left na).dvd_of_dvd_mul_left t
    rcases qr.2 (Y A x 1 n) with r|co
    · exact r
    exact co.dvd_of_dvd_mul_left y
  exact ofRank qr big (oddOfDvd d oz) d na (fullRank g qr big hp odd en ej only c v h) h pw eq

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.mixedWitness
