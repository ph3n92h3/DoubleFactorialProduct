import OddMass

/-! An integer substitute for the use of Bertrand's postulate in the length
    estimate. No primality or smoothness assumption is needed for the size bound. -/
namespace DoubleFactorial.Odd

private theorem stepRatio {c x : Nat} (h : x+1≤c) :
    x^2*(c+2) ≤ (x+1)^2*c := by
  have l := Nat.mul_le_mul_left x (show x≤c by omega)
  simp only [Nat.pow_two,Nat.succ_mul,Nat.mul_succ,Nat.add_mul]
  omega

private theorem shiftPow {c d : Nat} (pc : 0<c) (h : 2*d≤c) :
    (c+2)^d ≤ 4*c^d := by
  have aux : ∀ j, j≤d → (c-j)^2*(c+2)^j ≤ c^2*c^j := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have k := stepRatio (c:=c) (x:=c-(j+1)) (by omega)
      rw [show c-(j+1)+1=c-j by omega] at k
      rw [show (c+2)^(j+1)=(c+2)*(c+2)^j from Nat.pow_succ',← Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_right _ k)
      rw [Nat.mul_right_comm, Nat.pow_succ c j,← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (ih (by omega))
  have h2 := Nat.pow_le_pow_left (show c≤2*(c-d) by omega) 2
  rw [Nat.mul_pow] at h2
  have t := Nat.le_trans (aux d (Nat.le_refl _)) (Nat.mul_le_mul_right _ h2)
  rw [Nat.mul_comm (2^2),Nat.mul_assoc] at t
  exact Nat.le_of_mul_le_mul_left t (Nat.pow_pos (by omega))

theorem blockQuarter {b : Nat} (hb : 0<b) (d : Nat) :
    (b+2*d)^d ≤ 4^d*block b d := by
  induction d with
  | zero => simp [block]
  | succ d ih =>
    let c := b+2*d
    have u := Nat.le_trans (shiftPow (c:=c) (d:=d) (by unfold c; omega)
      (by unfold c; omega)) (Nat.mul_le_mul_left 4 ih)
    rw [block,Nat.pow_succ,show b+2*(d+1)=c+2 by unfold c; omega,show 4^(d+1)=4*4^d from Nat.pow_succ']
    apply Nat.le_trans (Nat.mul_le_mul_right _ u)
    apply Nat.le_of_eq
    ac_rfl

theorem logLowerFrom {b d : Nat} {xs : List Nat} (rep : Represents b d xs)
    (top : 2≤(b+2*d).log2) : 2^(((b+2*d).log2-2)*d) ≤ value xs := by
  have bt := Nat.log2_self_le (n:=b+2*d) (by have := rep.1; omega)
  have bd := Nat.le_trans (Nat.pow_le_pow_left bt d) (blockQuarter (by have := rep.1; omega : 0<b) d)
  rw [rep.2.2.2.2.2,show 2^(b+2*d).log2=4*2^((b+2*d).log2-2) by
    rw [show 4=2^2 by decide,← Nat.pow_add, Nat.add_sub_cancel' (by omega)],
    Nat.mul_pow,← Nat.pow_mul] at bd
  exact Nat.le_of_mul_le_mul_left bd (Nat.pow_pos (by decide))

theorem logLower {b d : Nat} {xs : List Nat} (rep : Represents b d xs)
    (large : 65536≤b+2*d) : 2^(((b+2*d).log2-2)*d) ≤ value xs :=
  logLowerFrom rep ((Nat.le_log2 (by omega)).mpr (by omega))

/-- Three times the order of 3 on a single slot is at most twice
    the binary height of the endpoint plus a rounding allowance. -/
theorem logOrder {b d k : Nat} {xs : List Nat} (rep : Represents b d xs)
    (dv : 3^k ∣ value xs) :
    6*k < 4*((b+2*d).log2+1)+3*d := by
  obtain ⟨f,lf,hf⟩ := Mass.factBound (d-1)
  have hd := rep.2.2.1
  by_cases low : k≤f
  · omega
  rw [← rep.2.2.2.2.2] at dv
  have req : Required (block b d) d (3^(k-f)) := by
    refine ⟨3,f,k-f,Orders.three,by decide,rfl,?_,?_⟩
    · rw [Nat.add_sub_cancel' (by omega)]
      exact dv
    exact fun h => Nat.not_succ_le_self f ((hf.iff (by decide)).mp h)
  have bd := requiredBound (by omega) req
  have hi : b+2*d<2^((b+2*d).log2+1) :=
    Nat.lt_of_not_ge (fun h => Nat.not_succ_le_self _ ((Nat.le_log2 (by omega)).mpr h))
  have sq := Nat.pow_lt_pow_left (Nat.lt_of_le_of_lt bd hi) (by decide : 2≠0)
  have p := Nat.pow_le_pow_left (by decide : 2^3≤3^2) (k-f)
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 2] at p
  rw [← Nat.pow_mul,← Nat.pow_mul] at sq
  have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_le_of_lt p sq)
  omega

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.logLower
#print axioms DoubleFactorial.Odd.logOrder
