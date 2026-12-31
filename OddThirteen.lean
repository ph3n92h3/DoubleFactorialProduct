import OddWindow

/-! From three neighbouring terms to all lengths. -/
namespace DoubleFactorial.Odd
open Orders

namespace Four

def InBlock (b d n : Nat) := ∃ i, 1≤i ∧ i≤d ∧ n=b+2*i

theorem term {b d n : Nat} (h : InBlock b d n) : n ∣ block b d := by
  obtain ⟨i,lo,hi,rfl⟩ := h
  induction d with
  | zero => omega
  | succ d ih =>
    rw [block]
    by_cases e : i=d+1
    · rw [e]; exact Nat.dvd_mul_right _ _
    exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _

private theorem short {b d : Nat} (hb : 9≤b)
    (s : ∀ n, InBlock b d n → Supported n) : d≤5 := by
  apply Nat.le_of_not_gt
  intro g
  have h := hits (a:=b+2) (by omega) (s _ ⟨1,by omega,by omega,rfl⟩)
    (s _ ⟨2,by omega,by omega,rfl⟩) (s _ ⟨3,by omega,by omega,rfl⟩)
  have j := hits (a:=b+8) (by omega) (s _ ⟨4,by omega,by omega,rfl⟩)
    (s _ ⟨5,by omega,by omega,rfl⟩) (s _ ⟨6,by omega,by omega,rfl⟩)
  omega

private theorem factDvd {i j : Nat} (h : i≤j) : fact i ∣ fact j := by
  induction h with
  | refl => exact Nat.dvd_refl _
  | step _ ih =>
    rw [fact]
    exact Nat.dvd_mul_left_of_dvd ih _

private theorem atSlot {b d q : Nat} (h : OddGap.Slot (b+2*d) d q) :
    ∃ n, InBlock b d n ∧ q ∣ n := by
  obtain ⟨r,lr,t⟩ := h
  rw [show ((b+2*d : Nat) : Int)-2*(r : Int) = ↑(b+2*(d-r) : Nat) by omega] at t
  exact ⟨_,⟨d-r,by omega,by omega,rfl⟩,Int.ofNat_dvd.mp t⟩

private theorem uniqueFive {b d a n : Nat} (bd : d≤5)
    (ha : InBlock b d a) (hn : InBlock b d n) (x : 5 ∣ a) (y : 25 ∣ n) :
    25 ∣ a := by
  obtain ⟨i,lo,hi,rfl⟩ := ha
  obtain ⟨j,lj,hj,rfl⟩ := hn
  have w := Nat.dvd_trans (by decide : 5 ∣ 25) y
  rw [show i=j by omega]
  exact y

private theorem localize {b d : Nat} (hb : 9≤b) (hd : 3≤d)
    (s : ∀ n, InBlock b d n → Supported n) {n : Nat}
    (point : InBlock b d n) (div : 5 ∣ n) :
    ∃ a, InBlock b d a ∧ 5 ∣ a ∧ ¬25 ∣ a ∧ 49 ∣ block b d := by
  obtain ⟨i,lo,hi,rfl⟩ := point
  let j := min i (d-2)
  let u := b+2*j
  have lj : 1≤j := by unfold j; omega
  have hj : j+2≤d := by unfold j; omega
  have f : 5 ∣ u ∨ 5 ∣ u+2 ∨ 5 ∣ u+4 := by
    have cover : b+2*i=u ∨ b+2*i=u+2 ∨ b+2*i=u+4 := by unfold u j; omega
    rcases cover with e|e|e
    · exact .inl (e ▸ div)
    · exact .inr (.inl (e ▸ div))
    · exact .inr (.inr (e ▸ div))
  have p : InBlock b d u := ⟨j,lj,by omega,rfl⟩
  have q : InBlock b d (u+2) := ⟨j+1,by omega,by omega,by unfold u; omega⟩
  have r : InBlock b d (u+4) := ⟨j+2,by omega,by omega,by unfold u; omega⟩
  obtain ⟨a,v,c,w,d11,perm⟩ := orient (by unfold u; omega) (s _ p) (s _ q) (s _ r)
  obtain ⟨pa,pv,pc⟩ := (perm (InBlock b d)).mp ⟨p,q,r⟩
  have g : 5 ∣ a ∨ 5 ∣ v ∨ 5 ∣ c := by
    apply Classical.byContradiction
    intro none
    have no := (perm (fun t => ¬5 ∣ t)).mpr
      ⟨fun h => none (.inl h),fun h => none (.inr (.inl h)),fun h => none (.inr (.inr h))⟩
    exact f.elim no.1 (fun h => h.elim no.2.1 no.2.2)
  have gt : ∀ m, InBlock b d m → 7<m := by
    rintro m ⟨k,_,_,rfl⟩; omega
  obtain ⟨h,m,k⟩ := constraints w d11 (Nat.lt_trans (by decide) (gt _ pv)) (gt _ pc)
    (s _ pa) (s _ pv) (s _ pc) g
  exact ⟨a,pa,h,m,Nat.dvd_trans k (term pc)⟩

theorem long {b d : Nat} {xs : List Nat} (rep : Represents b d xs)
    (hd : 3≤d) (dv : df 11 ∣ value xs) (miss : ¬13 ∣ value xs) : False := by
  have ch := rep.2.2.2.2.1
  have eqn := rep.2.2.2.2.2
  have h11 := Nat.dvd_trans (by decide +kernel : 11 ∣ df 11) dv
  have hb := (forced ch (by decide : 9%2=1) (by decide +kernel) (by decide) h11).1
  have s : ∀ n, InBlock b d n → Supported n :=
    fun _ t => supported (shape ch miss) (by rw [← eqn]; exact term t)
  have bd := short (Nat.le_of_lt hb) s
  have loss : ¬5 ∣ fact (d-1) := fun h =>
    (by decide : ¬5 ∣ fact 4) (Nat.dvd_trans h (factDvd (by omega)))
  have req : Required (block b d) d 5 := ⟨5,0,1,five,by decide,rfl,by
    rw [eqn]; exact Nat.dvd_trans (by decide +kernel : 5 ∣ df 11) dv,loss⟩
  obtain ⟨n,p,f⟩ := atSlot (slot (by omega) (Nat.le_refl _) req)
  obtain ⟨a,h,u,v,k⟩ := localize (Nat.le_of_lt hb) hd s p f
  have slot25 : OddGap.Slot (b+2*d) d 25 :=
    propagatedSlot (k:=2) (j:=1) (f:=0) seven (by decide) (by decide)
      ch (by omega) eqn k five (by decide) (by decide) loss (by decide)
  obtain ⟨m,r,y⟩ := atSlot slot25
  exact v (uniqueFive bd h r u y)

/-- This obstruction concerns a single triple, even inside a product whose
    other terms have unrestricted prime divisors. -/
theorem noWindow25 {a : Nat} (ha : 9≤a) (u : Supported a) (v : Supported (a+2))
    (w : Supported (a+4)) (f : 25 ∣ a ∨ 25 ∣ a+2 ∨ 25 ∣ a+4) : False := by
  obtain ⟨x,y,z,win,h,perm⟩ := orient ha u v w
  obtain ⟨sx,sy,sz⟩ := (perm Supported).mp ⟨u,v,w⟩
  obtain ⟨_,hy,hz⟩ := (perm (fun n => 9≤n)).mp ⟨ha,by omega,by omega⟩
  have l : 25 ∣ x ∨ 25 ∣ y ∨ 25 ∣ z := by
    apply Classical.byContradiction
    intro none
    have no := (perm (fun t => ¬25 ∣ t)).mpr
      ⟨fun h => none (.inl h),fun h => none (.inr (.inl h)),fun h => none (.inr (.inr h))⟩
    exact f.elim no.1 (fun h => h.elim no.2.1 no.2.2)
  have div : ∀ k : Nat, 25 ∣ k → 5 ∣ k := fun k => Nat.dvd_trans (by decide : 5 ∣ 25)
  have g : 5 ∣ x ∨ 5 ∣ y ∨ 5 ∣ z :=
    l.imp (div _) (Or.imp (div _) (div _))
  obtain ⟨d,m,_⟩ := constraints win h (by omega) (by omega) sx sy sz g
  unfold Window at win
  rcases l with r|r|r
  · exact m r
  · have := div _ r; omega
  · have := div _ r; omega

end Four

theorem classifyAwayThirteen {c b : Nat} {xs : List Nat} (miss : ¬13 ∣ value xs) :
    Solution c b xs ↔ c=27 ∧ b=23 ∧ xs=[5,5,3] := by
  constructor
  · intro sol
    apply Classical.byContradiction
    intro other
    have dv := necessaryEleven sol other
    obtain ⟨d,_,rep⟩ := (cancel ..).mp sol
    by_cases t : d=2
    · subst d; exact Four.pair rep dv miss
    exact Four.long rep (by have := rep.2.2.1; omega) dv miss
  · rintro ⟨rfl,rfl,rfl⟩
    exact example27

theorem allAwayThirteen {c b : Nat} {xs : List Nat}
    (hb : 3≤b) (pb : b%2=1) (pc : c%2=1) (ne : xs ≠ []) (ch : chain b xs)
    (miss : ¬13 ∣ value xs) : df c=df b*value xs ↔ Families c b xs :=
  allIff hb pb pc ne ch (classifyAwayThirteen miss).mp

theorem necessaryThirteen {c b : Nat} {xs : List Nat} (sol : Solution c b xs)
    (other : ¬(c=27 ∧ b=23 ∧ xs=[5,5,3])) : df 13 ∣ value xs := by
  have d : 13 ∣ value xs := Classical.byContradiction fun h =>
    other ((classifyAwayThirteen h).mp sol)
  exact (forced sol.2.2.2.2.2.1 (by decide : 11%2=1) (by decide +kernel) (by decide) d).2

/-- Equivalence for the remaining cases, with no height or sieve hypotheses. -/
theorem remainingThirteen : Classification ↔
    ∀ b d xs, Represents b d xs → df 13 ∣ block b d →
      (d=2 → ¬(PrimePower (b+2) ∨ PrimePower (b+4)) ∧
        ¬∃ t : Nat, block b d=1155*(t*t)) →
      (∀ i p k, 1≤i → i≤d → PrimeDivisor p → 1≤k → b+2*i=p^k → p≤4*d) → False := by
  constructor
  · intro h b d xs rep dv
    exact fun _ _ => residualReduction.mp h b d xs rep
      (Nat.dvd_trans (nested (by decide : 11%2=1) (by decide) (by decide)) dv)
  · intro h
    apply remaining.mpr
    intro b d xs rep dv notPure bound
    have sol : Solution (b+2*d) b xs := (cancel ..).mpr ⟨d,rfl,rep⟩
    have other : ¬(b+2*d=27 ∧ b=23 ∧ xs=[5,5,3]) := by
      rintro ⟨_,rfl,rfl⟩
      rw [rep.2.2.2.2.2] at dv
      exact (by decide +kernel : ¬df 11 ∣ value [5,5,3]) dv
    have d13 := necessaryThirteen sol other
    apply h b d xs rep (by rw [rep.2.2.2.2.2]; exact d13) _ bound
    intro two
    refine ⟨notPure two,?_⟩
    subst d
    rintro ⟨t,e⟩
    rw [rep.2.2.2.2.2] at dv e
    exact noSquare1155 rep dv e

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.remainingThirteen
#print axioms DoubleFactorial.Odd.Four.noWindow25
#print axioms DoubleFactorial.Odd.classifyAwayThirteen
#print axioms DoubleFactorial.Odd.allAwayThirteen
