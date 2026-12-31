import GapData

/-! Odd endpoints and simultaneous congruences. No coprimality assumptions. -/
namespace OddGap

def Slot (n D q : Nat) : Prop :=
  ∃ r : Nat, r < D ∧ (q : Int) ∣ (n : Int) - 2*(r : Int)

def wt (M : Nat) (u : Term) : Int :=
  ↑(M / u.1 * u.2.1) - ↑(M / u.1 * u.2.2)

def total (M : Nat) (xs : List Term) : Int := ↑(plus M xs) - ↑(minus M xs)
def mass (M : Nat) (xs : List Term) := plus M xs + minus M xs

def hits (n D q : Nat) (xs : List Term) : Prop :=
  Slot n D q ∧ ∀ u ∈ xs, Slot n D u.1

private theorem divides {xs : List Term} {u : Term} (h : u ∈ xs) : u.1 ∣ modulus xs := by
  induction xs with
  | nil => simp at h
  | cons v vs ih =>
    change u.1 ∣ v.1 * modulus vs
    rcases List.mem_cons.mp h with rfl | t
    · exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih t) (Nat.dvd_mul_left _ _)

private theorem scaled {M : Nat} {u : Term} (h : u.1 ∣ M) : (M : Int) ∣ wt M u * ↑u.1 := by
  unfold wt
  rw [Int.sub_mul, ← Int.natCast_mul, ← Int.natCast_mul, Nat.mul_right_comm,
    Nat.div_mul_cancel h, Nat.mul_right_comm (M / u.1), Nat.div_mul_cancel h]
  exact Int.dvd_sub (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _))
    (Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _))

private theorem addMass (M : Nat) (u : Term) (us : List Term) :
    (wt M u).natAbs + mass M us ≤ mass M (u :: us) := by
  have h := Int.natAbs_sub_le (↑(M / u.1 * u.2.1)) (↑(M / u.1 * u.2.2))
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at h
  unfold mass wt
  change _ ≤ M / u.1 * u.2.1 + plus M us + (M / u.1 * u.2.2 + minus M us)
  omega

private theorem addTotal (M : Nat) (u : Term) (us : List Term) :
    total M (u::us) = wt M u + total M us := by
  unfold total wt
  change (↑(M / u.1 * u.2.1 + plus M us) : Int) - ↑(M / u.1 * u.2.2 + minus M us) = _
  rw [Int.natCast_add, Int.natCast_add]
  omega

private theorem scale {M q : Nat} {w x : Int}
    (h : (M : Int) ∣ w * ↑q) (e : (q : Int) ∣ x) : (M : Int) ∣ w * x := by
  obtain ⟨z,hz⟩ := e
  rw [hz, ← Int.mul_assoc]
  exact Int.dvd_mul_of_dvd_left h

private theorem combine {n D M r : Nat} (hr : r < D) (xs : List Term)
    (coeff : ∀ u ∈ xs, (M : Int) ∣ wt M u * ↑u.1)
    (slots : ∀ u ∈ xs, Slot n D u.1) :
    ∃ e : Int, e.natAbs ≤ (D-1)*mass M xs ∧
      (M : Int) ∣ total M xs * ((n : Int) - 2*r) - 2*e := by
  induction xs with
  | nil => exact ⟨0, by simp, by simp [total, plus, minus]⟩
  | cons u us ih =>
    obtain ⟨s,hs,hq⟩ := slots u (by simp)
    obtain ⟨z,hz,he⟩ := ih (fun x hx => coeff x (by simp [hx]))
      (fun x hx => slots x (by simp [hx]))
    refine ⟨wt M u * ((s : Int) - r) + z, ?_, ?_⟩
    · apply Nat.le_trans (Int.natAbs_add_le _ _)
      rw [Int.natAbs_mul]
      apply Nat.le_trans _ (Nat.mul_le_mul_left (D-1) (addMass M u us))
      rw [Nat.mul_add, Nat.mul_comm (D-1) (wt M u).natAbs]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) hz
    · have hv := scale (coeff u (by simp)) hq
      rw [addTotal]
      have dist : ∀ a b c d : Int, a+b-(c+d)=a-c+(b-d) := by omega
      rw [Int.add_mul, Int.mul_add, dist]
      apply Int.dvd_add _ he
      rw [Int.mul_left_comm (2 : Int), ← Int.mul_sub]
      have : (n : Int) - 2*r - 2*((s : Int)-r) = n - 2*s := by omega
      rw [this]
      exact hv

theorem sound {H D q a n : Nat} {xs : List Term} (ok : check H D q a xs = true)
    (lower : 2*(D-1) < n) (odd : n%2 = 1) (upper : n < 2^H) : ¬ hits n D q xs := by
  let M := q * modulus xs
  simp only [check, Bool.and_eq_true] at ok
  obtain ⟨⟨ha,cong⟩,small⟩ := ok
  have ha := Nat.eq_of_beq_eq_true ha
  have small : a * 2^H + 2*((D-1)*mass M xs) < M := Nat.ble_eq.mp small
  have coeff : ∀ u ∈ xs, (M : Int) ∣ wt M u * ↑u.1 :=
    fun _ hu => scaled (Nat.dvd_trans (divides hu) (Nat.dvd_mul_left _ q))
  have h0 : (M : Int) ∣ ((a : Int) - total M xs) * ↑q := by
    have h := congrArg (fun x : Nat => (x : Int)) (Nat.eq_of_beq_eq_true cong)

    rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul (a + _), Int.natCast_mul (plus _ _),
      Int.natCast_add] at h
    have hd := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
    rw [← Int.sub_mul] at hd
    have e : (a : Int) - total M xs = (a : Int) + ↑(minus M xs) - ↑(plus M xs) := by
      unfold total; omega
    rw [e]
    exact hd
  rintro ⟨⟨r,hr,div⟩,slots⟩
  obtain ⟨z,hz,he⟩ := combine (M:=M) hr xs coeff slots
  have hv := scale (M:=M) h0 div
  have h := Int.dvd_add hv he
  rw [Int.sub_mul] at h
  have hx : (M : Int) ∣ (a : Int)*((n : Int) - 2*r) - 2*z := by
    have eq : ∀ x y z : Int, x-y+(y-z)=x-z := by omega
    rw [eq] at h
    exact h
  have hlt : ((a : Int)*((n : Int) - 2*r) - 2*z).natAbs < (M : Int).natAbs := by
    apply Nat.lt_of_le_of_lt (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul, Int.natAbs_mul]
    apply Nat.lt_of_le_of_lt _ small
    exact Nat.add_le_add (Nat.mul_le_mul_left a (by omega)) (Nat.mul_le_mul_left 2 hz)
  have eq := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hx hlt
  have e : (a : Int)*((n : Int) - 2*r) = 2*z := by omega
  have hm := congrArg (fun v : Int => v%2) e
  change ((a : Int)*((n : Int) - 2*r))%2 = (2*z)%2 at hm
  rw [Int.mul_emod, Int.mul_emod 2 z] at hm
  rw [show (a : Int)%2=1 by omega, show ((n : Int)-2*r)%2=1 by omega] at hm
  simp at hm

end OddGap
#print axioms OddGap.sound


