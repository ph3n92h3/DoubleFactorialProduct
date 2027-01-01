import OddPrimitive

/-! Both signs of the prime-power test for the represented pair. -/
namespace DoubleFactorial.Odd.Lucas
open Units Rank Uniform Orders

theorem pairPower {b n p u k : Nat} {ys : List Nat} (rep : Represents b 2 ys)
    (dv : df 13 ∣ value ys) (h : Expansion (b+3) u n)
    (pr : PrimeDivisor p) (big : 1<p) (div : p^(k+1) ∣ n) :
    Test (p^(k+1)) (b+2) 2 ys ∧ Test (p^(k+1)) (b+4) 2 ys := by
  have prod : (b+2)*(b+4)=value ys := by have := pairSquare rep; grind
  exact (blockPower (i:=1) rep (by decide) (by decide) h pr big div).2
    (.inr (.inr (by rw [show b+2*1+2=b+4 by omega,show b+2*1=b+2 by omega,prod]; exact dv)))

/-- In the remaining branch both neighbours pass the test for *every*
    prime divisor of the Pell index, including 3. -/
theorem pairBoth {b n p u : Nat} {ys : List Nat} (rep : Represents b 2 ys)
    (dv : df 13 ∣ value ys) (h : Expansion (b+3) u n)
    (pr : PrimeDivisor p) (big : 1<p) (div : p ∣ n) :
    Test p (b+2) 2 ys ∧ Test p (b+4) 2 ys := by
  have z := pairPower (k:=0) rep dv h pr big (by rwa [Nat.pow_one])
  rw [show p^(0+1)=p from Nat.pow_one p] at z
  exact z

/-- Testable using the residual valuations alone, without choosing a Pell unit. -/
def EvenAt (z : Nat) (ys : List Nat) : Prop :=
  ∃ q, PrimeDivisor q ∧ 5≤q ∧ q%2=1 ∧ q ∣ z ∧ 0<total q ys ∧ 2 ∣ total q ys

theorem Test.even {z p : Nat} {ys : List Nat} (t : Test p z 2 ys)
    (hp : 3≤p) : EvenAt z ys := by
  obtain ⟨q,e,pr,big,odd,_,lo,pe,d,_,v⟩ := t
  have h := v (by omega)
  have l := Nat.dvd_trans (Nat.pow_dvd_pow q (by omega : 1≤2*e)) d
  rw [Nat.pow_one] at l
  exact ⟨q,pr,by omega,odd,l,by omega,by omega⟩

theorem indexPrime {n : Nat} (odd : n%2=1) (large : 1<n) :
    ∃ p, 3≤p ∧ PrimeDivisor p ∧ p ∣ n := by
  apply Classical.byContradiction
  intro h
  have d : n ∣ 1 := by
    apply dividesOfOrders odd
    intro p hp pr o
    have cp := (pr.2 n).resolve_left fun dv => h ⟨p,by omega,pr,dv⟩
    exact ⟨0,⟨n,by simp,cp⟩,by simp⟩
  have := Nat.dvd_one.mp d
  omega

theorem forceFirst {b n u : Nat} {ys : List Nat} (rep : Represents b 2 ys)
    (dv : df 13 ∣ value ys) (h : Expansion (b+3) u n)
    (miss : ¬(EvenAt (b+2) ys ∧ EvenAt (b+4) ys)) : n=1 := by
  have ob := rep.2.1
  have odd : ¬2 ∣ n := by
    obtain ⟨_,D,v,g,x⟩ := h
    exact oddIndex g (by rw [← x]; omega)
  by_cases z : n=1
  · exact z
  obtain ⟨p,hp,pr,d⟩ := indexPrime (n:=n) (by omega) (by omega)
  obtain ⟨s,t⟩ := pairBoth rep dv h pr (by omega) d
  exact False.elim (miss ⟨Test.even s hp,Test.even t hp⟩)

theorem fundamentalOfFirst {b D y : Nat} {ys : List Nat} (rep : Represents b 2 ys)
    (eq : value ys=D*(y*y)) (first : ∀ n u, Expansion (b+3) u n → n=1) :
    FundamentalAt D (b+3) := by
  have pw := positive ys
  have pd : 0<D := by
    by_cases z : D=0
    · rw [z,Nat.zero_mul] at eq; omega
    omega
  have py : 0<y := by
    by_cases z : y=0
    · rw [z,Nat.zero_mul,Nat.mul_zero] at eq; omega
    omega
  have g : UnitEq D (b+3) y := by unfold UnitEq; rw [pairSquare rep,eq]
  obtain ⟨u,v,hu,hv,f,_,_,least⟩ := leastUnit pd g py
  obtain ⟨n,ex,_⟩ := generate f g hu least
  have hn := first n u ⟨hu,D,v,f,ex⟩
  exact fundamentalIff.mpr ⟨u,v,hv,f,least,by rw [← hn]; exact ex⟩

theorem sparseFundamental {b D y : Nat} {ys : List Nat} (rep : Represents b 2 ys)
    (dv : df 13 ∣ value ys) (eq : value ys=D*(y*y))
    (miss : ¬(EvenAt (b+2) ys ∧ EvenAt (b+4) ys)) : FundamentalAt D (b+3) := by
  exact fundamentalOfFirst rep eq (fun _ _ e => forceFirst rep dv e miss)

/-- No hypothesis on the Pell index or on the number of factors.
    One side may contain arbitrarily many primes to odd order. -/
theorem sparseExclusion {b m D y A s t : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (dv : df 13 ∣ value (m::xs))
    (eq : value (m::xs)=D*(y*y)) (free : ∀ a, 1<a → ¬a*a ∣ D)
    (big : 4^(2*(m*A))≤value (m::xs)) (g : UnitEq D s t) (pt : 0<t) (low : s≤D^A) :
    EvenAt (b+2) (m::xs) ∧ EvenAt (b+4) (m::xs) := by
  apply Classical.byContradiction
  intro miss
  exact Nat.not_le_of_lt (noSmallUnit rep (sparseFundamental rep dv eq miss) free big g pt) low

theorem movingExclusion {b m D y A : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (dv : df 13 ∣ value (m::xs))
    (eq : value (m::xs)=D*(y*y)) (big : 2*3^(16*A)≤m) (low : D≤A*m) :
    EvenAt (b+2) (m::xs) ∧ EvenAt (b+4) (m::xs) := by
  apply Classical.byContradiction
  intro miss
  exact Nat.not_le_of_lt (superlinear rep (sparseFundamental rep dv eq miss) big) low

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.pairBoth
#print axioms DoubleFactorial.Odd.Lucas.movingExclusion
#print axioms DoubleFactorial.Odd.Lucas.sparseExclusion
#print axioms DoubleFactorial.Odd.Lucas.pairPower
