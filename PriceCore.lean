import PrimeSteps
import JuCheck
import OddFloors

/-! Integer costs of the two sharp estimates. All prices use 1/256 bit.
    The weights deliberately omit 3 and 5, which have no valuation discount. -/
namespace DoubleFactorial.Odd.Price

def theta (n : Nat) := T ((n-1)/2)

theorem increasing {i j : Nat} (le : i≤j) (sm : j<100000) : theta i ≤ theta j := by
  suffices aux : ∀ u v, u≤v → v≤49999 → T u ≤ T v from
    aux _ _ (by omega) (by omega)
  intro u v h k
  induction v with
  | zero => rw [show u=0 by omega]; exact Nat.le_refl _
  | succ v ih =>
    by_cases eq : u=v+1
    · rw [eq]; exact Nat.le_refl _
    have w := step v (by omega)
    rw [stepOK,Bool.and_eq_true] at w
    exact Nat.le_trans (ih (by omega) (by omega)) (Nat.ble_eq.mp w.1)

def inc (p : Nat) := theta p - theta (p-1)

theorem increment {p : Nat} (hi : p<100000) (o : p%2=1) (hp : 7≤p)
    (pr : ∀ a, 1<a → a<p → ¬a ∣ p) : p^256 ≤ 2^(inc p) := by
  let i := (p-3)/2
  have h : p=2*i+3 := by unfold i; omega
  have w := step i (by omega)
  simp only [stepOK,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,← h] at w
  rcases w.2 with (s|⟨⟨a,b⟩,c⟩)|r
  · omega
  · exact False.elim (pr _ a b (Nat.dvd_of_mod_eq_zero c))
  unfold inc theta
  rwa [show (p-1)/2=i+1 by omega,show (p-1-1)/2=i by omega]

def cuts : List (Nat × Nat) :=
  [(3,2176),(5,3201),(7,3201),(9,3201),(11,3079),(13,2584),(15,2542),
   (19,5083),(23,5082),(29,7043),(39,8752),(49,6916),(59,6008),(79,9371),
   (99,8476),(119,8030),(159,1112),(199,667),(239,445)]

def bands (pair : Bool) := if pair then cuts else []

def discount (v : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d,w)::ds => (if d≤v then w else 0) + discount v ds

def rebate (m n : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (d,w)::ds => w * theta (min n (m/d)) + rebate m n ds

private theorem discMono {i j : Nat} (le : i≤j) (ds : List (Nat × Nat)) :
    discount i ds ≤ discount j ds := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons x ds ih =>
    obtain ⟨d,w⟩ := x
    rw [discount,discount]
    exact Nat.add_le_add (by split <;> split <;> omega) ih

private theorem discMax (v : Nat) (ds : List (Nat × Nat)) :
    discount v ds ≤ (ds.map Prod.snd).sum := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons x ds ih =>
    obtain ⟨d,w⟩ := x
    rw [discount,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by split <;> simp) ih

theorem discBound (v : Nat) (pair : Bool) : discount v (bands pair) ≤ 89192 :=
  Nat.le_trans (discMax v _) (by cases pair <;> decide +kernel)

set_option maxRecDepth 4096 in
theorem joint {p k m : Nat} (hp : 7≤p) (val : (m/p+1)/2≤k) :
    Ju.penalty p k + (discount (m/p) cuts : Int) ≤ 89192 := by
  have test : (List.range 121).all (fun j =>
      decide (Ju.penalty 7 j + (discount (2*j) cuts : Int) ≤ 89192)) = true := by decide +kernel
  have e : ¬(p=3 ∨ p=5) := by omega
  by_cases sm : k≤120
  · have t := List.all_eq_true.mp test k (List.mem_range.mpr (by omega))
    rw [decide_eq_true_eq] at t
    have z : Ju.penalty p k=Ju.penalty 7 k := by
      unfold Ju.penalty
      rw [ite_eq_right e,ite_eq_right (show ¬((7:Nat)=3 ∨ (7:Nat)=5) by decide)]
    rw [z]
    have := discMono (show m/p≤2*k by omega) cuts
    omega
  rw [Ju.penalty,ite_eq_right e,ite_eq_left (by omega : 120≤k)]
  have z : discount (m/p) cuts ≤ 86969 := Nat.le_trans (discMax _ _) (by decide +kernel)
  omega

theorem rebateStep {m p : Nat} (h : 1≤p) (sm : p<100000)
    (ds : List (Nat × Nat)) (pos : ∀ x ∈ ds, 0<x.1) :
    rebate m p ds = rebate m (p-1) ds + discount (m/p) ds * inc p := by
  induction ds with
  | nil => simp [rebate,discount]
  | cons x ds ih =>
    obtain ⟨d,w⟩ := x
    have hd : 0<d := pos (d,w) (by simp)
    rw [rebate,rebate,discount,ih (fun x hx => pos x (by simp [hx])),Nat.add_mul]
    have iff : d≤m/p ↔ p≤m/d := by
      rw [Nat.le_div_iff_mul_le h,Nat.le_div_iff_mul_le hd,Nat.mul_comm]
    by_cases small : p≤m/d
    · rw [ite_eq_left (iff.mpr small),Nat.min_eq_left small,Nat.min_eq_left (by omega : p-1≤m/d)]
      have ww : w*theta (p-1) + w*inc p = w*theta p := by
        rw [← Nat.mul_add,inc,Nat.add_sub_of_le (increasing (by omega : p-1≤p) sm)]
      omega
    rw [ite_eq_right (mt iff.mp small),Nat.min_eq_right (by omega : m/d≤p),
      Nat.min_eq_right (by omega : m/d≤p-1),Nat.zero_mul]
    omega

theorem posBands (pair : Bool) : ∀ x ∈ bands pair, 0<x.1 := by
  have aux : (bands pair).all (fun x => decide (0<x.1))=true := by cases pair <;> decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp aux x hx)

theorem rebateMono {i j m n : Nat} (le : i≤j) (ln : m≤n) (sm : n<100000)
    (ds : List (Nat × Nat)) : rebate i m ds ≤ rebate j n ds := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons x ds ih =>
    obtain ⟨d,w⟩ := x
    rw [rebate,rebate]
    have d' : i/d≤j/d := Nat.div_le_div_right le
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (increasing (by omega) (by omega))) ih

def cost (pair : Bool) (a b : Nat) :=
  89192*(1001+theta b) - rebate a a (bands pair)

def capAt (w f : Nat) := ((2*f+41860)*256+w)/(39022*256)

def upper (w : Nat) := max 64 (max (min 161 (capAt w 917711)) (capAt w 840075))

def bound (pair : Bool) (w : Nat) := if pair then upper w else upper w / 2 + 1

theorem costBound {a m b : Nat} (pair : Bool) (ha : a≤m) (hb : m≤b) (sm : b<100000) :
    bound pair (cost pair m m) ≤ bound pair (cost pair a b) := by
  have u := increasing hb sm
  have r := rebateMono ha ha (by omega) (bands pair)
  unfold cost bound upper capAt
  split <;> omega

end DoubleFactorial.Odd.Price
#print axioms DoubleFactorial.Odd.Price.joint
