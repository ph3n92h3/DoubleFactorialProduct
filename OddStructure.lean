import OddSeven
import OddValuation

/-! Structural constraints on odd double factorial products. -/
namespace DoubleFactorial.Odd

private theorem hasPrime (n : Nat) (h : 1<n) : ∃ q, 1<q ∧ PrimeDivisor q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : PrimeDivisor n
    · exact ⟨n,h,hp,Nat.dvd_refl _⟩
    have : ∃ u v, n=u*v ∧ 1<u ∧ 1<v := by
      apply Classical.byContradiction
      intro no
      exact hp (Orders.byFactors h (fun u v e a b => no ⟨u,v,e,a,b⟩))
    obtain ⟨u,v,e,a,b⟩ := this
    have lt : u<n := by
      have t := Nat.mul_lt_mul_of_pos_left b (by omega : 0<u)
      rw [Nat.mul_one] at t
      omega
    obtain ⟨q,l,p,d⟩ := ih u lt a
    exact ⟨q,l,p,Nat.dvd_trans d ⟨v,e⟩⟩

/-- Compare prime powers using a prime of the reduced denominator. -/
theorem dividesOfAllOrders {a b : Nat} (pa : 0<a)
    (h : ∀ q : Nat, 1<q → PrimeDivisor q → q ∣ a → ∃ t, Rank.Exact q t a ∧ q^t ∣ b) :
    a ∣ b := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ pa
  have co : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  have ea : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eb : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  by_cases e : a/g=1
  · rw [e,Nat.mul_one] at ea
    exact ea ▸ (show g ∣ b from Nat.gcd_dvd_right _ _)
  have ha : 1<a/g := by
    by_cases z : a/g=0
    · rw [z,Nat.mul_zero] at ea; omega
    exact Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero z) (Ne.symm e)
  obtain ⟨q,l,p,d⟩ := hasPrime _ ha
  have daq : q ∣ a := Nat.dvd_trans d ⟨g,by rw [Nat.mul_comm,ea]⟩
  obtain ⟨t,⟨r,form,cr⟩,dvd⟩ := h q l p daq
  have da : a ∣ b*r := by
    rw [form]
    exact Nat.mul_dvd_mul dvd (Nat.dvd_refl _)
  have dab : a/g ∣ (b/g)*r := by
    apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [ea,← Nat.mul_assoc,eb]
    exact da
  have ar := co.dvd_of_dvd_mul_left dab
  have := cr.eq_one_of_dvd (Nat.dvd_trans d ar)
  omega

theorem dividesOfOrders {a b : Nat} (odd : a%2=1)
    (h : ∀ q : Nat, 1<q → PrimeDivisor q → q%2=1 → ∃ t, Rank.Exact q t a ∧ q^t ∣ b) :
    a ∣ b := by
  apply dividesOfAllOrders (by omega)
  intro q l p dv
  apply h q l p
  obtain ⟨t,et⟩ := dv
  rw [et,Nat.mul_mod] at odd
  by_cases even : q%2=0
  · simp [even] at odd
  omega

private theorem oddPow {p : Nat} (odd : p%2=1) (k : Nat) : df p ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih,parity p (by omega),odd]

private theorem cancelPowers {a b e : Nat} (ha : 0 < a) (he : 0 < e)
    (dvd : a^e ∣ b^e) : a ∣ b := by
  let g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have co : (a/g).Coprime (b/g) := Nat.coprime_div_gcd_div_gcd hg
  have ea : g*(a/g)=a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have eb : g*(b/g)=b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have d : (a/g)^e ∣ (b/g)^e := by
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (n:=e) hg)
    rw [← Nat.mul_pow,← Nat.mul_pow,ea,eb]
    exact dvd
  have eq := (Nat.pow_eq_one.mp ((co.pow e e).eq_one_of_dvd d)).resolve_right (by omega)
  rw [eq,Nat.mul_one] at ea
  exact ea ▸ (show g ∣ b from Nat.gcd_dvd_right _ _)

/-- Odd analogue of the multiplicity argument in Xiao's paper. The exponent e
    may be arbitrary and does not occur in the conclusion. -/
theorem primePowerIff {p m w e : Nat} {xs : List Nat}
    (prime : PrimeDivisor p) (odd : p%2 = 1) (big : 1 < p)
    (ch : chain m xs) (he : 0 < e) (eqn : w^e = value xs)
    (k : Nat) : p^k ∣ w ↔ df p ^ k ∣ w := by
  constructor
  · intro div
    have dd : p^(k*e) ∣ value xs := by
      rw [← eqn,Nat.pow_mul]
      obtain ⟨z,h⟩ := div
      rw [h,Nat.mul_pow]
      exact Nat.dvd_mul_right _ _
    have le := ((Rank.valueExact prime odd big ch).iff big).mp dd
    apply cancelPowers (Nat.pow_pos (pos _)) he
    rw [eqn,← Nat.pow_mul]
    apply dividesOfOrders (oddPow odd _)
    intro q qbig hq oq
    refine ⟨(k*e)*Rank.ord q p,(Rank.dfExact hq oq qbig odd).pow _,
      ((Rank.valueExact hq oq qbig ch).iff qbig).mpr ?_⟩
    exact Nat.le_trans (Nat.mul_le_mul_right _ le) (Rank.totalCompare (by omega) big xs)
  · intro div
    obtain ⟨z,h⟩ := element odd odd (Nat.le_refl p)
    rw [h,Nat.mul_pow] at div
    exact Nat.dvd_trans (Nat.dvd_mul_right _ _) div

/-- Every new solution has an entire copy of 11!! in its residual product. -/
theorem necessaryEleven {c b : Nat} {xs : List Nat} (sol : Solution c b xs)
    (other : ¬ (c = 27 ∧ b = 23 ∧ xs = [5,5,3])) : df 11 ∣ value xs := by
  have d : 11 ∣ value xs := by
    apply Classical.byContradiction
    intro h
    exact other ((classifyAwayEleven h).mp sol)
  exact (forced sol.2.2.2.2.2.1 (by decide : 9%2=1) (by decide +kernel) (by decide) d).2

/-- Combine the prime-multiplicity argument with the overlapping-block
    estimate. A forced power p^k imposes congruences at every odd prime q
    dividing p!!, with the exact factorial loss. -/
theorem propagatedSlot {p m b d k q j f : Nat} {xs : List Nat}
    (prime : PrimeDivisor p) (odd : p%2 = 1) (big : 1 < p)
    (ch : chain m xs) (hd : 1 ≤ d)
    (eqn : block b d = value xs) (div : p^k ∣ block b d)
    (hq : PrimeDivisor q) (oq : q.Coprime 2) (inc : q^j ∣ df p)
    (loss : ¬ q^(f+1) ∣ fact (d-1)) (fit : f ≤ j*k) :
    OddGap.Slot (b+2*d) d (q^(j*k-f)) := by
  have h := (primePowerIff (w:=block b d) prime odd big ch (by decide : 0<1)
    (by rw [Nat.pow_one, eqn]) k).mp div
  apply slot hd (Nat.le_refl _)
  refine ⟨q,f,j*k-f,hq,oq,rfl,?_,loss⟩
  rw [Nat.add_sub_of_le fit,Nat.pow_mul]
  apply Nat.dvd_trans _ h
  obtain ⟨r,e⟩ := inc
  rw [e,Nat.mul_pow]
  exact Nat.dvd_mul_right _ _


/-- Nonunits in nonincreasing order. The first alternative is the recurrence. -/
def Families (c b : Nat) (xs : List Nat) : Prop :=
  (c = b+2 ∧ c = value xs) ∨ (c = 27 ∧ b = 23 ∧ xs = [5,5,3])

theorem allIff {c b : Nat} {xs : List Nat}
    (hb : 3 ≤ b) (pb : b%2 = 1) (pc : c%2 = 1) (ne : xs ≠ []) (ch : chain b xs)
    (elim : Solution c b xs → c = 27 ∧ b = 23 ∧ xs = [5,5,3]) :
    df c = df b * value xs ↔ Families c b xs := by
  constructor
  · intro e
    have big : 1 < value xs := by
      cases xs with
      | nil => contradiction
      | cons x xs =>
        have := ch.1
        have := lower x
        have := Nat.le_mul_of_pos_right (df x) (positive xs)
        change 1 < df x * value xs
        omega
    have lt : b < c := by
      apply Nat.lt_of_not_ge
      intro le
      have h := Nat.mul_lt_mul_of_pos_left big (pos b)
      rw [Nat.mul_one,← e] at h
      exact Nat.not_le_of_lt h (mono le)
    by_cases g : c = b+2
    · subst c
      rw [df,Nat.mul_comm _ (value xs)] at e
      exact Or.inl ⟨rfl,Nat.eq_of_mul_eq_mul_right (pos b) e⟩
    · exact Or.inr (elim ⟨hb,pb,pc,by omega,ne,ch,e⟩)
  · rintro (⟨rfl,eq⟩ | ⟨rfl,rfl,rfl⟩)
    · rw [df,eq,Nat.mul_comm]
    · exact example27.2.2.2.2.2.2

/-- For arbitrary endpoints, the full equivalence away from 11. -/
theorem allAwayEleven {c b : Nat} {xs : List Nat}
    (hb : 3 ≤ b) (pb : b%2=1) (pc : c%2=1) (ne : xs ≠ []) (ch : chain b xs)
    (miss : ¬ 11 ∣ value xs) : df c = df b * value xs ↔ Families c b xs :=
  allIff hb pb pc ne ch (classifyAwayEleven miss).mp

/-- Sharp remaining implication. No upper bounds or search tables. -/
theorem residualReduction : Classification ↔
    ∀ b d xs, Represents b d xs → df 11 ∣ block b d → False := by
  constructor
  · intro h b d xs rep dvd
    obtain ⟨rfl,rfl⟩ := reduction.mp h b d xs rep
    exact (by decide +kernel : ¬ df 11 ∣ block 23 2) dvd
  · intro h c b xs
    constructor
    · intro sol
      apply Classical.byContradiction
      intro other
      have forced := necessaryEleven sol other
      obtain ⟨d,_,rep⟩ := (cancel _ _ _).mp sol
      exact h _ _ _ rep (by rw [rep.2.2.2.2.2]; exact forced)
    · rintro ⟨rfl,rfl,rfl⟩
      exact example27

end DoubleFactorial.Odd

#print axioms DoubleFactorial.Odd.primePowerIff
#print axioms DoubleFactorial.Odd.propagatedSlot
#print axioms DoubleFactorial.Odd.allAwayEleven
#print axioms DoubleFactorial.Odd.residualReduction
