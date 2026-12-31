import OddJoint

/-! A primorial bound without a prime table or asymptotic estimates. -/
namespace DoubleFactorial.Odd.Uniform
open Rank

private theorem chooseBound (n a b : Nat) (eq : n=a+b) :
    ∃ C, 0<C ∧ C≤2^(n-1) ∧ fact n=fact a*fact b*C := by
  induction n generalizing a b with
  | zero => exact ⟨1,by decide,by decide,by rw [show a=0 by omega, show b=0 by omega]; rfl⟩
  | succ n ih =>
    have p : 1≤2^(n+1-1) := Nat.pow_pos (by decide)
    match a,b with
    | 0,b => exact ⟨1,by decide,p,by rw [show b=n+1 by omega,show fact 0=1 by rfl,Nat.one_mul,Nat.mul_one]⟩
    | a,0 => exact ⟨1,by decide,p,by rw [show a=n+1 by omega,show fact 0=1 by rfl,Nat.mul_one,Nat.mul_one]⟩
    | a+1,b+1 =>
      obtain ⟨C,h,l,e⟩ := ih a (b+1) (by omega)
      obtain ⟨F,f,g,j⟩ := ih (a+1) b (by omega)
      refine ⟨C+F,by omega,?_,?_⟩
      · rw [show n+1-1=n-1+1 by omega,Nat.pow_succ]
        omega
      · rw [fact,Nat.mul_add]
        have r : fact (a+1)*fact (b+1)*C=(a+1)*fact n := by
          rw [fact,e]; ac_rfl
        have t : fact (a+1)*fact (b+1)*F=(b+1)*fact n := by
          rw [show fact (b+1)=(b+1)*fact b from rfl,j]; ac_rfl
        rw [r,t,← Nat.add_mul,← eq]

private theorem inFactorial {p m : Nat} (hp : 1<p) (le : p≤m) : p ∣ fact m := by
  induction le with
  | refl =>
    cases p with
    | zero => omega
    | succ p => rw [fact]; exact Nat.dvd_mul_right _ _
  | step _ ih => rw [fact]; exact Nat.dvd_mul_left_of_dvd ih _

private theorem awayFactorial {p m : Nat} (prime : PrimeDivisor p) (lt : m<p) :
    p.Coprime (fact m) := by
  induction m with
  | zero => exact Nat.coprime_one_right _
  | succ m ih =>
    rw [fact]
    exact ((prime.2 _).resolve_left (fun dv => Nat.not_le_of_lt lt
      (Nat.le_of_dvd (by omega) dv))).mul_right (ih (by omega))

/-- A common multiple of all primes up to m of size at most 4^m. -/
theorem primeCover (m : Nat) :
    ∃ B, 0<B ∧ B≤4^m ∧ ∀ p, PrimeDivisor p → 1<p → p≤m → p ∣ B := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases little : m≤1
    · exact ⟨1,by decide,Nat.pow_pos (by decide),fun _ _ _ _ => by omega⟩
    let a := m/2
    let b := (m+1)/2
    obtain ⟨B,pb,lb,key⟩ := ih b (by unfold b; omega)
    obtain ⟨C,pc,lc,eq⟩ := chooseBound m a b (by unfold a b; omega)
    refine ⟨B*C,Nat.mul_pos pb pc,?_,?_⟩
    · apply Nat.le_trans (Nat.mul_le_mul lb lc)
      rw [show 4=2^2 by decide,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold b; omega)
    intro p pr big le
    by_cases l : p≤b
    · exact Nat.dvd_mul_right_of_dvd (key p pr big l) _
    have dv := inFactorial big le
    rw [eq] at dv
    have co := (awayFactorial (m:=a) pr (by unfold a b at *; omega)).mul_right
      (awayFactorial (m:=b) pr (by omega))
    exact Nat.dvd_mul_left_of_dvd (co.dvd_of_dvd_mul_left dv) _

theorem supportedBound {z m k : Nat} {xs : List Nat} (ch : chain m xs)
    (odd : z%2=1) (dv : z ∣ value xs)
    (low : ∀ q, PrimeDivisor q → 1<q → q%2=1 → ¬ q^(k+1) ∣ z) :
    z≤4^(m*k) := by
  obtain ⟨B,pb,lb,key⟩ := primeCover m
  rw [Nat.pow_mul]
  apply Nat.le_trans _ (Nat.pow_le_pow_left lb k)
  apply Nat.le_of_dvd (Nat.pow_pos pb)
  apply dividesOfOrders odd
  intro q big pr oq
  obtain ⟨e,h⟩ := exactAt pr big z (by omega)
  refine ⟨e,h,?_⟩
  by_cases d : q ∣ z
  · have le := primeCap pr big oq ch (Nat.dvd_trans d dv)
    have t := key q pr big le
    have l : e≤k := Nat.le_of_not_gt fun hi => low q pr big oq ((h.iff big).mpr hi)
    apply Nat.dvd_trans (Nat.pow_dvd_pow q l)
    obtain ⟨s,eq⟩ := t
    rw [eq,Nat.mul_pow]
    exact Nat.dvd_mul_right _ _
  have z0 : e=0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    exact d (by simpa using (h.iff big).mpr (show 1≤e from pos))
  rw [z0,Nat.pow_zero]
  exact Nat.one_dvd _

theorem radicalBound {D b m : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (dv : D ∣ value (m::xs)) (free : ∀ a, 1<a → ¬a*a ∣ D) : D≤4^m := by
  obtain ⟨u,v,_,t⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨u,v,Nat.le_refl _,t⟩
  have odd : D%2=1 := by
    have ow := block_parity b 1
    rw [rep.2.2.2.2.2,rep.2.1] at ow
    obtain ⟨j,c⟩ := dv
    rw [c,Nat.mul_mod] at ow
    by_cases z : D%2=0
    · simp [z] at ow
    omega
  simpa using supportedBound (k:=1) ch odd dv
    (fun q _ big _ => by rw [Nat.pow_two]; exact free q big)

private theorem centreLarge {b m A : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (big : 4^(2*(m*A))≤value (m::xs)) : 4^(m*A)<b+3 := by
  apply Nat.lt_of_not_ge
  intro low
  have h := Nat.mul_le_mul low low
  rw [pairSquare rep,← Nat.pow_add,← Nat.two_mul] at h
  omega

theorem massive {m A : Nat} {xs : List Nat}
    (big : 2*3^(12*A)≤m) : 4^(2*(m*A))≤value (m::xs) := by
  let k := (m+3)/4
  have le := tailLower (a:=12*A) (k:=k) (m:=m) (by unfold k; omega)
  have h := Nat.mul_le_mul_right A (show m≤4*k by unfold k; omega)
  have f : 3*(m*A)≤12*A*k := by grind
  have low : df m≤value (m::xs) := Nat.le_mul_of_pos_right _ (positive xs)
  apply Nat.le_trans _ (Nat.le_trans le low)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0<3) f)
  rw [Nat.pow_mul,Nat.pow_mul 3]
  exact Nat.pow_le_pow_left (by decide) _

/-- A fundamental pair in a squarefree class rules out every polynomially
    small positive Pell solution, even if D grows exponentially in m. -/
theorem noSmallUnit {D b m A s t : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (one : FundamentalAt D (b+3))
    (free : ∀ a, 1<a → ¬a*a ∣ D) (big : 4^(2*(m*A))≤value (m::xs))
    (g : Units.UnitEq D s t) (pt : 0<t) : D^A<s := by
  obtain ⟨y,_,u,least⟩ := one
  have l := least s t g pt
  have z := Nat.mul_le_mul_left D (Nat.mul_le_mul l l)
  unfold Units.UnitEq at u g
  rw [pairSquare rep] at u
  have dv : D ∣ value (m::xs) := ⟨_,Nat.add_right_cancel u⟩
  have h := Nat.pow_le_pow_left (radicalBound rep dv free) A
  rw [← Nat.pow_mul] at h
  apply Nat.lt_of_not_ge
  intro a
  have a' := Nat.mul_le_mul (Nat.le_trans a h) (Nat.le_trans a h)
  rw [← Nat.pow_add,← Nat.two_mul] at a'
  omega

/-- For sufficiently large mass, each term of the pair has a high prime power.
    Neither the prime nor the exponent is prescribed by a finite list. -/
theorem highBoth {b m k : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (big : 4^(2*(m*(k+1)))≤value (m::xs)) :
    ∀ z, z=b+2 ∨ z=b+4 → ∃ p, PrimeDivisor p ∧ 1<p ∧ p%2=1 ∧ p^(k+1) ∣ z := by
  intro z which
  obtain ⟨u,v,_,t⟩ := rep.2.2.2.2.1
  have ch : chain m (m::xs) := ⟨u,v,Nat.le_refl _,t⟩
  have ob := rep.2.1
  have dv : z ∣ value (m::xs) := by
    rw [← rep.2.2.2.2.2]
    change z ∣ (b+4)*((b+2)*1)
    rw [Nat.mul_one]
    rcases which with rfl|rfl
    · exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_mul_right _ _
  apply Classical.byContradiction
  intro no
  have h := supportedBound (k:=k) ch (by omega) dv
    (fun p pr hp op d => no ⟨p,pr,hp,op,d⟩)
  have f := centreLarge rep big
  rw [Nat.mul_succ,Nat.pow_add] at f
  have j := Nat.mul_le_mul_left (4^(m*k)) (Nat.pow_le_pow_right (by decide : 0<4)
    (show 1≤m by omega))
  rw [Nat.pow_one] at j
  omega

/-- Includes classes of arbitrarily large size. If δ divides 2r, the
    explicit solution (r(2r/δ)+1, 2r/δ) has first coordinate at most D². -/
theorem noShortDivision {D b m r δ : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (one : FundamentalAt D (b+3))
    (free : ∀ a, 1<a → ¬a*a ∣ D) (pr : 0<r) (pd : 0<δ)
    (eq : D=r*r+δ) (big : 4^(2*(m*2))≤value (m::xs)) : ¬δ ∣ 2*r := by
  rintro ⟨k,h⟩
  have pk : 0<k := by
    by_cases z : k=0
    · rw [z,Nat.mul_zero] at h; omega
    omega
  have normS : Units.UnitEq D (r*k+1) k := by
    unfold Units.UnitEq
    rw [eq]
    have a := congrArg (fun z => z*k) h
    grind
  have a := noSmallUnit rep one free big normS pk
  have l := Nat.le_mul_of_pos_left k pd
  have f := Nat.mul_le_mul_left r (show k≤2*r by omega)
  rw [Nat.mul_left_comm r 2] at f
  have two : 2≤D := by
    have := Nat.mul_pos pr pr
    omega
  have g := Nat.mul_le_mul_right D two
  rw [Nat.pow_two] at a
  omega

end DoubleFactorial.Odd.Uniform
#print axioms DoubleFactorial.Odd.Uniform.primeCover
#print axioms DoubleFactorial.Odd.Uniform.highBoth
#print axioms DoubleFactorial.Odd.Uniform.noSmallUnit
#print axioms DoubleFactorial.Odd.Uniform.noShortDivision
