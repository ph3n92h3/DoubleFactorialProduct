import Init

/-! Checking the two numerical columns used in the sharp height estimate.
    The external source data are supplied by multi/audit_ju.py. No analytic
    theorem about these columns is declared here. -/
namespace DoubleFactorial.Odd.Ju

structure Row where
  slope : Int
  price : Int
  fees : List Int
  two : List Int
  three : List Int × List Int
  five : List Int × List Int
  other : List Int × List Int
  absent : Int × Int

def Row.spec (r : Row) : Bool :=
  decide (r.slope = -19511) && decide (r.price = 45866) &&
  decide (r.fees = [840075,858141,917711]) &&
  decide (0≤r.absent.1) && decide (0≤r.absent.2)

def Row.get (r : Row) (p : Nat) (side : Bool) (k : Nat) : Int :=
  let cs := if p=3 then r.three else if p=5 then r.five else r.other
  let t := if side then cs.1 else cs.2
  (t[min k 120]?.getD (-1000000)) - r.price

def Row.atTwo (r : Row) (k : Nat) : Int := r.two[k]?.getD (-1000000) - r.price

def penalty (p k : Nat) : Int :=
  if p=3 ∨ p=5 then 89192
  else if 120≤k then 2223 else if 100≤k then 2668 else if 80≤k then 3335
  else if 60≤k then 4447 else if 50≤k then 12477 else if 40≤k then 20953
  else if 30≤k then 30324 else if 25≤k then 36332 else if 20≤k then 43248
  else if 15≤k then 52000 else if 12≤k then 59043 else if 10≤k then 64125
  else if 8≤k then 69208 else if 7≤k then 71750 else if 6≤k then 74334
  else if 5≤k then 77413 else if 4≤k then 80614 else if 3≤k then 83815
  else if 2≤k then 87016 else 89192

def test (a b : Row) (p : Nat) (side : Bool) : Bool :=
  (List.range 120).all fun i =>
    decide (-penalty p (i+1) ≤ a.get p side (i+1) + b.get p side (i+1))

def valid (a b : Row) : Bool :=
  a.spec && b.spec &&
    decide (-41860 ≤ a.atTwo 1 + b.atTwo 1) &&
    decide (-41860 ≤ a.atTwo 2 + b.atTwo 2) &&
    [3,5,7].all (fun p => test a b p true && test a b p false)

theorem atTwoBound {a b : Row} (ok : valid a b = true) {k : Nat} (h : k=1 ∨ k=2) :
    -41860 ≤ a.atTwo k + b.atTwo k := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases h with rfl|rfl
  · exact ok.1.1.2
  exact ok.1.2

theorem rowSpecs {a b : Row} (ok : valid a b=true) :
    a.spec=true ∧ b.spec=true := by
  simp only [valid,Bool.and_eq_true] at ok
  exact ok.1.1.1

theorem entryBound {a b : Row} (ok : valid a b = true) (p : Nat) (side : Bool)
    {k : Nat} (pos : 0<k) :
    -penalty p k ≤ a.get p side k + b.get p side k := by
  simp only [valid,Bool.and_eq_true] at ok
  have s : test a b p side = true := by
    have both (j : Nat) (hj : j ∈ [3,5,7]) : test a b j side=true := by
      have v := List.all_eq_true.mp ok.2 j hj
      rw [Bool.and_eq_true] at v
      cases side
      · exact v.2
      exact v.1
    by_cases t : p=3
    · subst p; exact both 3 (by simp)
    by_cases f : p=5
    · subst p; exact both 5 (by simp)
    simpa only [test,Row.get,penalty,t,f,ite_false,or_self,
      show ¬(7:Nat)=3 by decide,show ¬(7:Nat)=5 by decide] using both 7 (by simp)
  unfold test at s
  have hit := List.all_eq_true.mp s (min k 120 - 1) (List.mem_range.mpr (by omega))
  rw [decide_eq_true_eq,Nat.sub_add_cancel (by omega : 1≤min k 120)] at hit
  by_cases small : k≤120
  · rwa [Nat.min_eq_left small] at hit
  have hi : 120≤k := by omega
  rw [Nat.min_eq_right hi] at hit
  simpa only [Row.get,penalty,Nat.min_eq_right hi,hi,ite_true,Nat.le_refl,Nat.min_self] using hit

end DoubleFactorial.Odd.Ju
#print axioms DoubleFactorial.Odd.Ju.entryBound
