import OddStructure

/-! A pair representing a product of odd double factorials has no prime-power
    member unless it is the exceptional pair 25, 27. -/
namespace DoubleFactorial.Odd
open Orders

private theorem smallCofactor {b : Nat} {xs : List Nat} (ch : chain b xs)
    (miss : ¬ 25 ∣ value xs) : ∃ n : Nat, value xs ∣ df 13 * 3^n := by
  induction xs generalizing b with
  | nil => exact ⟨0,Nat.one_dvd _⟩
  | cons u us ih =>
    obtain ⟨hu,pu,ub,tail⟩ := ch
    change ¬ 25 ∣ df u * value us at miss
    by_cases lo : u < 5
    · obtain ⟨n,d⟩ := ih tail (fun h => miss (Nat.dvd_mul_left_of_dvd h _))
      refine ⟨n+1,?_⟩
      rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm _ 3]
      change df u * value us ∣ 3 * _
      rw [show u=3 by omega]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) d
    have hi : u < 15 := by
      apply Nat.lt_of_not_ge
      intro ge
      exact miss (Nat.dvd_mul_right_of_dvd (Nat.dvd_trans
        (by decide +kernel : 25 ∣ df 15) (nested (by decide) pu ge)) _)
    have no : ¬ 5 ∣ value us := fun h => miss (Nat.mul_dvd_mul
      (element (by decide : 5%2=1) pu (by omega)) h)
    suffices ∃ n : Nat, value us ∣ 3^n by
      obtain ⟨n,d⟩ := this
      exact ⟨n,Nat.mul_dvd_mul (nested pu (by decide) (by omega)) d⟩
    clear ih miss hu hi lo pu ub
    induction us generalizing u with
    | nil => exact ⟨0,Nat.dvd_refl _⟩
    | cons v vs ih =>
      obtain ⟨hv,pv,_,t⟩ := tail
      change ¬ 5 ∣ df v * value vs at no
      have low : v < 5 := Nat.lt_of_not_ge fun g =>
        no (Nat.dvd_mul_right_of_dvd (element (by decide) pv g) _)
      obtain ⟨n,d⟩ := ih v t (fun h => no (Nat.dvd_mul_left_of_dvd h _))
      refine ⟨n+1,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm _ 3,show v=3 by omega]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) d

private theorem threeCongruence {x w : Nat} (a : 5 ∣ w) (b : 11 ∣ w)
    (diff : 3^x=w+2 ∨ w=3^x+2) : 17 ≤ x ∧ ¬ 25 ∣ w := by
  have e : w=3^x+2 := by
    rcases diff with d|d
    · have t : (3^x)^5%11=1 := by
        rw [Nat.pow_right_comm,Nat.pow_mod,show 3^5%11=1 by decide,Nat.one_pow]
      rw [Nat.pow_mod,show 3^x%11=2 by omega] at t
      contradiction
    exact d
  have f : 5 ∣ x+3 := by
    apply exactOrder (by decide : 1<11) (by decide : 0<5) (by decide : 3^5%11=1)
    · intro k d t
      have co := (five.2 k).resolve_left fun h =>
        (by decide : 3^(5/5)%11 ≠ 1) (t 5 h (by decide))
      exact co.symm.eq_one_of_dvd d
    · rw [Nat.pow_add,Nat.mul_mod,show 3^x%11=9 by omega]
  have g : 4 ∣ x+3 := by
    apply exactOrder (by decide : 1<5) (by decide : 0<4) (by decide : 3^4%5=1)
    · intro k d t
      have co := (two.2 k).resolve_left fun h =>
        (by decide : 3^(4/2)%5 ≠ 1) (t 2 h (by decide))
      exact (co.symm.pow_right 2).eq_one_of_dvd d
    · rw [Nat.pow_add,Nat.mul_mod,show 3^x%5=3 by omega]
  have both : 20 ∣ x+3 := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 5) g f
  have r : 3^x%25=13 := offset (a:=3) (by decide : 1<25) (by decide : 0<20)
    (by decide : 17<20) (by decide) both
  omega

private theorem noThree {b w x : Nat} {xs : List Nat} (ch : chain b xs)
    (eqn : 3^x*w=value xs) (dv : df 11 ∣ value xs)
    (diff : 3^x=w+2 ∨ w=3^x+2) : False := by
  rw [← eqn] at dv
  have d5 := ((by decide : Nat.Coprime 5 3).pow_right x).dvd_of_dvd_mul_left
    (Nat.dvd_trans (by decide +kernel : 5 ∣ df 11) dv)
  have d11 := ((by decide : Nat.Coprime 11 3).pow_right x).dvd_of_dvd_mul_left
    (Nat.dvd_trans (by decide +kernel : 11 ∣ df 11) dv)
  obtain ⟨large,miss⟩ := threeCongruence d5 d11 diff
  obtain ⟨n,d⟩ := smallCofactor ch (by
    rw [← eqn]
    exact fun h => miss (((by decide : Nat.Coprime 25 3).pow_right x).dvd_of_dvd_mul_left h))
  have p := Nat.pow_le_pow_right (by decide : 3>0) large
  have div : 3 ∣ 3^x := Nat.pow_dvd_pow 3 (by omega : 1≤x)
  have co := (three.2 w).resolve_left (by omega)
  rw [← eqn] at d
  have bd := Nat.le_of_dvd (pos 13) ((co.symm.pow_right n).dvd_of_dvd_mul_right
    (Nat.dvd_trans (Nat.dvd_mul_left _ _) d))
  have : df 13 = 135135 := by decide +kernel
  omega

private theorem wide {u v t : Nat} (g : u+t<v) {n : Nat} (hn : 1≤n) : u^n+t<v^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases z : n=0
    · rw [z,Nat.pow_one,Nat.pow_one]; exact g
    rw [Nat.pow_succ,Nat.pow_succ]
    have h := Nat.mul_lt_mul_of_pos_right (ih (by omega)) (show 0<v by omega)
    rw [Nat.add_mul] at h
    have := Nat.mul_le_mul_left (u^n) (show u ≤ v by omega)
    have := Nat.le_mul_of_pos_right t (show 0<v by omega)
    omega

private theorem noLarge {p k b w : Nat} {xs : List Nat} (ch : chain b xs)
    (eqn : p^k*w=value xs) (hp : PrimeDivisor p) (op : p%2=1) (big : 7 ≤ p)
    (hk : 1≤k) (hw : 0<w) (diff : p^k=w+2 ∨ w=p^k+2) : False := by
  have d := (primePowerIff (w:=p^k*w) hp op (by omega) ch (by decide : 0<1)
    (by rw [Nat.pow_one,eqn]) k).mp (Nat.dvd_mul_right _ _)
  have e : df p = p * df (p-2) := by
    conv => lhs; rw [show p=p-2+2 by omega,df]
    rw [show p-2+2=p by omega]
  rw [e,Nat.mul_pow] at d
  have le := Nat.le_of_dvd hw (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hp.1) d)
  have gap : p+2 < df (p-2) := by
    rw [show p-2=p-4+2 by omega,df]
    have h := Nat.mul_le_mul_left (p-4+2) (show 3 ≤ df (p-4) from
      Nat.le_trans (by omega) (lower _))
    omega
  have := wide gap hk
  omega

/-- No prime power can be a member of a pair in the remaining branch. -/
theorem noPureTerm {p k b w : Nat} {xs : List Nat} (ch : chain b xs)
    (eqn : p^k*w=value xs) (hp : PrimeDivisor p) (op : p%2=1) (big : 1<p)
    (hk : 1≤k) (hw : 0<w) (diff : p^k=w+2 ∨ w=p^k+2)
    (dv : df 11 ∣ value xs) : False := by
  by_cases ge : 7 ≤ p
  · exact noLarge ch eqn hp op ge hk hw diff
  rcases (show p=3 ∨ p=5 by omega) with rfl|rfl
  · exact noThree ch eqn dv diff
  rw [← eqn] at dv
  have d3 := ((by decide : Nat.Coprime 3 5).pow_right k).dvd_of_dvd_mul_left
    (Nat.dvd_trans (by decide +kernel : 3 ∣ df 11) dv)
  have d7 := ((by decide : Nat.Coprime 7 5).pow_right k).dvd_of_dvd_mul_left
    (Nat.dvd_trans (by decide +kernel : 7 ∣ df 11) dv)
  exact noIsolatedFive d3 d7 diff

def PrimePower (n : Nat) : Prop :=
  ∃ p k : Nat, 1<p ∧ PrimeDivisor p ∧ 1≤k ∧ n=p^k

private theorem oddBase {n p k : Nat} (o : n%2=1) (hk : 1≤k) (e : n=p^k) : p%2=1 := by
  cases k with
  | zero => omega
  | succ k =>
    rw [e,Nat.pow_succ,Nat.mul_mod] at o
    by_cases even : p%2=0
    · simp [even] at o
    omega

/-- Arbitrary odd indices and multiplicities, with a prime power at either endpoint. -/
theorem classifyPrimePowerPair {b : Nat} {xs : List Nat}
    (pure : PrimePower (b+2) ∨ PrimePower (b+4)) :
    Represents b 2 xs ↔ b=23 ∧ xs=[5,5,3] := by
  constructor
  · intro rep
    have sol : Solution (b+4) b xs := (cancel ..).mpr ⟨2,rfl,rep⟩
    apply Classical.byContradiction
    intro no
    have dv := necessaryEleven sol (fun h => no h.2)
    obtain ⟨_,ob,_,_,ch,eqn⟩ := rep
    change (b+4)*((b+2)*1)=value xs at eqn
    rw [Nat.mul_one] at eqn
    rcases pure with ⟨p,k,hp,pr,hk,e⟩|⟨p,k,hp,pr,hk,e⟩
    · rw [Nat.mul_comm,e] at eqn
      exact noPureTerm ch eqn pr (oddBase (by omega) hk e) hp hk (by omega) (by omega) dv
    · rw [e] at eqn
      exact noPureTerm ch eqn pr (oddBase (by omega) hk e) hp hk (by omega) (by omega) dv
  · rintro ⟨rfl,rfl⟩
    exact ⟨by decide,by decide,by decide,by decide,example27.2.2.2.2.2.1,by decide +kernel⟩

private theorem lowBlock (b d : Nat) : (b+2)^d ≤ block b d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_comm,block]
    exact Nat.mul_le_mul (by omega) ih

private theorem highBlock (b d : Nat) : block b d ≤ (b+2*d)^d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [block,Nat.pow_succ,Nat.mul_comm _ (b+2*(d+1))]
    exact Nat.mul_le_mul_left _ (Nat.le_trans ih (Nat.pow_le_pow_left (by omega) _))

/-- A length-d representation cannot have a term p^k with p > 4d. -/
theorem primePowerBase {b d p k i : Nat} {xs : List Nat}
    (rep : Represents b d xs) (hi : 1≤i) (endpt : i≤d)
    (hp : PrimeDivisor p) (hk : 1≤k) (e : b+2*i=p^k) : p ≤ 4*d := by
  obtain ⟨_,ob,hd,_,ch,eqn⟩ := rep
  have op := oddBase (by omega) hk e
  apply Nat.le_of_not_gt
  intro large
  have mid : 2*d+1 ≤ p-2*d := by omega
  have bot : 3^d ≤ df (p-2*d) := by
    have z := lowBlock 1 d
    have h := mono (show 1+2*d ≤ p-2*d by omega)
    rw [split,show df 1=1 by rfl,Nat.mul_one] at h
    exact Nat.le_trans z h
  let v := (p-2*d+2)*3
  have H : v^d ≤ df p := by
    have z := Nat.mul_le_mul (lowBlock (p-2*d) d) bot
    rw [← Nat.mul_pow,← split,show p-2*d+2*d=p by omega] at z
    exact z
  have div : p^k ∣ block b d := by
    rw [← e]
    clear eqn mid H bot large hd
    induction d with
    | zero => omega
    | succ d ih =>
      rw [block]
      by_cases t : i=d+1
      · rw [t]; exact Nat.dvd_mul_right _ _
      exact Nat.dvd_mul_left_of_dvd (ih (by omega)) _
  have inc := (primePowerIff (w:=block b d) hp op (by omega) ch (by decide : 0<1)
    (by rw [Nat.pow_one,eqn]) k).mp div
  have lim := Nat.le_trans (Nat.pow_le_pow_left H k)
    (Nat.le_trans (Nat.le_of_dvd (blockPos _ _) inc) (highBlock b d))
  rw [Nat.pow_right_comm] at lim
  have gap := wide (show p+2*d < v by unfold v; omega) hk
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_left (show b+2*d<v^k by omega) (by omega : d≠0)) lim

/-- The unresolved cases after applying the multiplicity obstructions. -/
theorem remaining : Classification ↔
    ∀ b d xs, Represents b d xs → df 11 ∣ block b d →
      (d=2 → ¬ (PrimePower (b+2) ∨ PrimePower (b+4))) →
      (∀ i p k, 1≤i → i≤d → PrimeDivisor p → 1≤k → b+2*i=p^k → p≤4*d) → False := by
  rw [residualReduction]
  constructor
  · exact fun h b d xs rep div _ _ => h b d xs rep div
  · intro h b d xs rep div
    apply h b d xs rep div _ (fun _ _ _ => primePowerBase rep)
    rintro rfl pure
    obtain ⟨rfl,rfl⟩ := (classifyPrimePowerPair pure).mp rep
    exact (by decide +kernel : ¬ df 11 ∣ block 23 2) div

/-- The two-factor equation cannot realize a pair containing a prime power. -/
theorem noSinglePair {a b : Nat} (ha : 3≤a) (oa : a%2=1) (ab : a≤b)
    (ob : b%2=1) (pure : PrimePower (b+2) ∨ PrimePower (b+4)) :
    df (b+4) ≠ df a * df b := by
  intro eqn
  have rep : Represents b 2 [a] := by
    refine ⟨by omega,ob,by decide,by simp,⟨ha,oa,ab,trivial⟩,?_⟩
    apply Nat.eq_of_mul_eq_mul_right (pos b)
    rw [← split]
    change df (b+4) = df a * 1 * df b
    rw [Nat.mul_one,eqn]
  have bad := ((classifyPrimePowerPair pure).mp rep).2
  cases bad

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.remaining
#print axioms DoubleFactorial.Odd.noSinglePair
#print axioms DoubleFactorial.Odd.classifyPrimePowerPair
