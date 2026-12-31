import Solution
import OddFloors
import OddSmall
import OddSmooth
import OddDirect
import DirectLedger
import GapLedger

namespace DoubleFactorial.Odd

/-- Consequences of Sections 2–4 of the manuscript, separated from the sieve. -/
def HeightBounds (c d m : Nat) : Prop :=
  m < 100000 ∧ d ≤ 64 ∧ c.log2 < (if d = 2 then 313146 else 164402) ∧
  ∀ row ∈ (if d = 2 then pairFloors else tripleFloors), row.1 ≤ c.log2 → row.2 ≤ m

def AnalyticEstimate : Prop :=
  ∀ b d m xs, Represents b d (m::xs) → 65536 ≤ b+2*d → 7 ≤ m → HeightBounds (b+2*d) d m

/-- A row applies when the residual product supplies its prime powers. -/
def GapApplies (c d w : Nat) : Prop :=
  ∃ rows ∈ OddGap.ledger, ∃ t ∈ rows, d ≤ t.D ∧ t.D ≤ 64 ∧ c < 2^t.H ∧
    Required w d t.q ∧ ∀ u ∈ t.terms, Required w d u.1

def DirectApplies (c d w : Nat) : Prop :=
  ∃ rows ∈ directLedger, ∃ t ∈ rows, d = t.d ∧ t.lo ≤ c ∧ c < t.hi ∧
    ∀ u ∈ t.steps, Required w d u.1

/-- Pure finite arithmetic obligation. There is no block equality here.
    The sizes, all prime powers and the factor list refer only to w. -/
def TableCoverage : Prop :=
  ∀ c d m xs, 65536 ≤ c → 2 ≤ d → 7 ≤ m → HeightBounds c d m →
    chain m (m::xs) →
    let w := value (m::xs)
    (2^(c.log2-1))^d < w → w ≤ c^d → (∀ q, Required w d q → q ≤ c) →
      GapApplies c d w ∨ DirectApplies c d w

theorem gapSound {b d : Nat} {xs : List Nat} (rep : Represents b d xs)
    (large : 65536 ≤ b+2*d) (app : GapApplies (b+2*d) d (value xs)) : False := by
  obtain ⟨rows,hr,t,ht,bound,le,hi,first,rest⟩ := app
  obtain ⟨_,pb,hd,_,_,eqn⟩ := rep
  rw [← eqn] at first rest
  apply OddGap.excludes (n:=b+2*d) hr ht (by omega) (by omega) hi
  exact ⟨slot (by omega) bound first, fun u hu => slot (by omega) bound (rest u hu)⟩

theorem coveredImpossible {b d : Nat} {xs : List Nat} (rep : Represents b d xs)
    (large : 65536 ≤ b+2*d)
    (app : GapApplies (b+2*d) d (value xs) ∨ DirectApplies (b+2*d) d (value xs)) :
    False := by
  rcases app with g | ⟨rows,hr,t,ht,len,lo,hi,needs⟩
  · exact gapSound rep large g
  · have ok := List.all_eq_true.mp (List.all_eq_true.mp directGood rows hr) t ht
    exact directSound rep ok len lo hi needs

theorem upperBlock {b c d : Nat} (h : b+2*d ≤ c) : block b d ≤ c^d := by
  induction d with
  | zero => simp [block]
  | succ d ih =>
    rw [block, Nat.pow_succ, Nat.mul_comm _ c]
    exact Nat.mul_le_mul h (ih (by omega))

theorem lowerBlock {b a d : Nat} (h : a < b+2) (hd : 1 ≤ d) : a^d < block b d := by
  have aux : ∀ n, a^n ≤ block b n := by
    intro n
    induction n with
    | zero => simp [block]
    | succ n ih =>
      rw [block,Nat.pow_succ,Nat.mul_comm _ a]
      exact Nat.mul_le_mul (by omega) ih
  cases d with
  | zero => omega
  | succ d =>
    rw [block,Nat.pow_succ,Nat.mul_comm _ a]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (aux d))
      (Nat.mul_lt_mul_of_pos_right (by omega) (blockPos _ _))

theorem requiredBound {b d q : Nat} (hd : 1 ≤ d) (req : Required (block b d) d q) :
    q ≤ b+2*d := by
  obtain ⟨r,hr,div⟩ := slot hd (Nat.le_refl d) req
  have dv : q ∣ b+2*d-2*r := by
    apply Int.ofNat_dvd.mp
    rw [Int.ofNat_sub (by omega), Int.natCast_mul]
    exact div
  exact Nat.le_trans (Nat.le_of_dvd (by omega) dv) (by omega)

theorem classify (estimate : AnalyticEstimate) (cover : TableCoverage) : Classification := by
  apply reduction.mpr
  intro b d xs rep
  have ⟨hb,_,hd,ne,ch,e⟩ := rep
  by_cases large : 65536 ≤ b+2*d
  · cases xs with
    | nil => contradiction
    | cons m xs =>
      obtain ⟨hm,pm,_,tail⟩ := ch
      by_cases smooth : m ≤ 5
      · have sol := (cancel _ _ _).mpr ⟨d,rfl,rep⟩
        have := ((classifySmooth (xs:=m::xs) ⟨hm,pm,smooth,tail⟩).mp sol).1
        omega
      have h7 : 7 ≤ m := by omega
      have bounds := estimate b d m xs rep large h7
      have len := bounds.2.1
      have lower : 2^((b+2*d).log2-1) < b+2 := by
        have t : 1 ≤ (b+2*d).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
        have h := Nat.log2_self_le (n:=b+2*d) (by omega)
        have eq : 2^((b+2*d).log2-1)*2 = 2^(b+2*d).log2 := by
          rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel t]
        omega
      apply False.elim
      apply coveredImpossible rep large
      apply cover (b+2*d) d m xs large hd h7 bounds ⟨hm,pm,Nat.le_refl _,tail⟩
      · rw [← e]
        exact lowerBlock lower (by omega)
      · rw [← e]
        exact upperBlock (Nat.le_refl _)
      · rw [← e]
        exact fun _ => requiredBound (by omega)
  · exact below _ _ _ rep (by omega) (by omega)

theorem oddTwo {a b d : Nat} (ha : 2 ≤ a) (hab : a ≤ b) (pa : a%2 = 1)
    (pb : b%2 = 1) (hd : 2 ≤ d) (h : df a = block b d) :
    Represents b d [a] :=
  ⟨by omega,pb,hd,by simp,⟨by omega,pa,hab,trivial⟩,by simp [value,h]⟩

theorem twoOddSmall {a b c : Nat} (ha : 2 ≤ a) (hab : a ≤ b) (pa : a%2 = 1)
    (hc : c < 65536) (e : df c = df a * df b) : c = b+2 ∧ c = df a := by
  obtain ⟨p,d,hd,rfl,h⟩ := reduce ha hab e
  by_cases one : d = 1
  · subst d; simp [block] at h; omega
  · have sol := (cancel _ _ _).mpr ⟨d,rfl,oddTwo ha hab pa (by omega) (by omega) h⟩
    have bad := ((classifySmall hc).mp sol).2.2
    simp at bad

theorem twoFactor (even : HickersonBound) (odd : Classification) :
    DoubleFactorial.Classification := by
  apply DoubleFactorial.reduction.mpr
  refine ⟨evenCase even, ?_⟩
  intro a b d ha hab pa pb hd h
  have sol := (cancel _ _ _).mpr ⟨d,rfl,oddTwo ha hab pa pb hd h⟩
  have bad := ((odd _ _ _).mp sol).2.2
  simp at bad

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.coveredImpossible
#print axioms DoubleFactorial.Odd.twoOddSmall
#print axioms DoubleFactorial.Odd.classify
#print axioms DoubleFactorial.Odd.twoFactor

