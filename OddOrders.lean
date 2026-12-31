import OddSlots

/-! The two possible orientations of a gap of two between positive powers
    of three and five. Only multiplicative orders and fixed congruences are used. -/
namespace DoubleFactorial.Odd.Orders

/-- Every divisor strictly between 1 and a prime would give a proper factorization. -/
theorem byFactors {p : Nat} (hp : 1 < p)
    (no : ∀ u v, p = u*v → 1 < u → 1 < v → False) : PrimeDivisor p := by
  refine ⟨by omega,fun x => ?_⟩
  let g := Nat.gcd p x
  have gp : g ∣ p := Nat.gcd_dvd_left _ _
  have gx : g ∣ x := Nat.gcd_dvd_right _ _
  by_cases e : g = 1
  · exact Or.inr e
  obtain ⟨k,h⟩ := gp
  have hg : 1 < g := by
    by_cases z : g = 0
    · rw [z,Nat.zero_mul] at h; omega
    omega
  have hk : k = 1 := by
    by_cases z : k = 0
    · rw [z,Nat.mul_zero] at h; omega
    exact Nat.le_antisymm (Nat.le_of_not_gt (no g k h hg)) (by omega)
  rw [hk,Nat.mul_one] at h
  exact Or.inl (h.symm ▸ gx)

theorem two : PrimeDivisor 2 := by
  apply byFactors (by decide)
  intro u v h hu hv
  have := Nat.mul_le_mul (show 2 ≤ u from hu) (show 2 ≤ v from hv)
  omega

theorem smallOdd {p : Nat} (h : 1 < p) (o : p%2=1) (l : p < 9) : PrimeDivisor p := by
  apply byFactors h
  intro u v e hu hv
  have a : u ≠ 2 := by intro t; rw [t] at e; omega
  have b : v ≠ 2 := by intro t; rw [t] at e; omega
  have := Nat.mul_le_mul (show 3 ≤ u by omega) (show 3 ≤ v by omega)
  omega

theorem three : PrimeDivisor 3 := smallOdd (by decide) (by decide) (by decide)
theorem five : PrimeDivisor 5 := smallOdd (by decide) (by decide) (by decide)

theorem multiple {a m d n : Nat} (hm : 1 < m)
    (h : a^d%m=1) (div : d ∣ n) : a^n%m=1 := by
  obtain ⟨k,rfl⟩ := div
  rw [Nat.pow_mul,Nat.pow_mod,h,Nat.one_pow,Nat.mod_eq_of_lt hm]

private theorem gcdPeriod {a m u v : Nat} (hm : 1 < m)
    (hu : a^u%m=1) (hv : a^v%m=1) : a^(Nat.gcd u v)%m=1 := by
  induction u,v using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left]; exact hv
  | H1 i j _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ hu
    have h := multiple hm hu (Nat.dvd_mul_right i (j/i))
    have e : a^(j%i+i*(j/i))%m=1 := by rw [Nat.mod_add_div]; exact hv
    rw [Nat.pow_add,Nat.mul_mod,h,Nat.mul_one,Nat.mod_mod] at e
    exact e

theorem exactOrder {a m n u : Nat} (hm : 1 < m) (_hn : 0 < n)
    (test : a^n%m=1)
    (primitive : ∀ k, k ∣ n → (∀ p, p ∣ k → p > 1 → a^(n/p)%m=1) → k = 1)
    (h : a^u%m=1) : n ∣ u := by
  let g := Nat.gcd n u
  have gn : g ∣ n := Nat.gcd_dvd_left _ _
  have gu : g ∣ u := Nat.gcd_dvd_right _ _
  obtain ⟨k,e⟩ := gn
  have hk := primitive k ⟨g,by rw [e,Nat.mul_comm]⟩ (by
    intro p d hp
    apply multiple hm (gcdPeriod hm test h)
    obtain ⟨l,rfl⟩ := d
    refine ⟨l,?_⟩
    have t : n = p*(g*l) := by rw [e,Nat.mul_left_comm]
    exact (congrArg (fun z => z / p) t).trans (Nat.mul_div_right _ (by omega)))
  rw [hk,Nat.mul_one] at e
  exact e.symm ▸ gu

private theorem order100 {u : Nat} (h : 3^u%125=1) : 100 ∣ u := by
  apply exactOrder (by decide : 1<125) (by decide : 0<100) (by decide +kernel) _ h
  intro k d t
  have a := (two.2 k).resolve_left fun e => (by decide +kernel : 3^(100/2)%125 ≠ 1)
    (t 2 e (by decide))
  have b := (five.2 k).resolve_left fun e => (by decide +kernel : 3^(100/5)%125 ≠ 1)
    (t 5 e (by decide))
  have co : k.Coprime 100 := (a.symm.pow_right 2).mul_right (b.symm.pow_right 2)
  exact co.eq_one_of_dvd d

private theorem order5 {u : Nat} (h : 5^u%11=1) : 5 ∣ u := by
  apply exactOrder (by decide : 1<11) (by decide : 0<5) (by decide +kernel) _ h
  intro k d t
  have a := (five.2 k).resolve_left fun e => (by decide +kernel : 5^(5/5)%11 ≠ 1)
    (t 5 e (by decide))
  exact a.symm.eq_one_of_dvd d

theorem order6 {a m u : Nat} (hm : 1 < m) (h6 : a^6%m=1)
    (h2 : a^2%m≠1) (h3 : a^3%m≠1) (h : a^u%m=1) : 6 ∣ u := by
  apply exactOrder hm (by decide : 0<6) h6 _ h
  intro k d t
  have a := (two.2 k).resolve_left fun e => h3 (t 2 e (by decide))
  have b := (three.2 k).resolve_left fun e => h2 (t 3 e (by decide))
  exact (a.symm.mul_right b.symm).eq_one_of_dvd d

theorem offset {a m n u r : Nat} (hm : 1 < m) (_hn : 0 < n)
    (hr : r < n) (period : a^n%m=1) (d : n ∣ u + (n-r)) :
    a^u%m=a^r%m := by
  obtain ⟨k,h⟩ := d
  cases k with
  | zero => rw [Nat.mul_zero] at h; omega
  | succ k =>
    rw [Nat.mul_succ] at h
    have e : u = n*k+r := by omega
    rw [e,Nat.pow_add,Nat.mul_mod,multiple hm period (Nat.dvd_mul_right n k),
      Nat.one_mul,Nat.mod_mod]

/-- The orientation with the power of five larger cannot occur once 3^x > 3. -/
theorem notLargerFive {x y : Nat} (hx : 2 ≤ x) (e : 5^y = 3^x+2) : False := by
  have z : 3^x%9=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 3 hx)
  have u : 5^(y+1)%9=1 := by
    rw [Nat.pow_succ,e,Nat.mul_mod,Nat.add_mod,z]
  have dy : 6 ∣ y+1 := order6 (by decide : 1<9) (by decide) (by decide) (by decide) u
  have v : 5^y%7=3 := offset (a:=5) (by decide : 1<7) (by decide : 0<6)
    (by decide : 5<6) (by decide) dy
  have w : 3^x%7=1 := by omega
  have dx : 6 ∣ x := order6 (by decide : 1<7) (by decide) (by decide) (by decide) w
  have mx : 3^x%4=1 := multiple (by decide) (by decide : 3^6%4=1) dx
  have my : 5^y%4=1 := multiple (by decide) (by decide : 5^1%4=1) (Nat.one_dvd _)
  omega

/-- A short order argument at 125, 11 and 101 replaces a residue table. -/
theorem notLargeFivePower {x y : Nat} (hy : 3 ≤ y) (e : 3^x = 5^y+2) : False := by
  have z : 5^y%125=0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 5 hy)
  have u : 3^(x+57)%125=1 := by
    rw [Nat.pow_add,e,Nat.mul_mod,Nat.add_mod,z]
  have dx := order100 u
  have v : 3^x%11=5 := offset (a:=3) (by decide : 1<11) (by decide : 0<100)
    (by decide : 43<100) (by decide +kernel) dx
  have w : 5^y%11=3 := by
    rw [e] at v
    exact (show ∀ a : Nat, (a+2)%11=5 → a%11=3 by intro a h; omega) _ v
  have dy : 5 ∣ y+3 := order5 (by rw [Nat.pow_add,Nat.mul_mod,w])
  have m : 3^x%101=26 := offset (a:=3) (by decide : 1<101) (by decide : 0<100)
    (by decide : 43<100) (by decide +kernel) dx
  have r : 5^y%101=24 := by
    rw [e] at m
    exact (show ∀ a : Nat, (a+2)%101=26 → a%101=24 by intro a h; omega) _ m
  have s : (5^5)^y%101=36 := offset (a:=5^5) (by decide : 1<101) (by decide : 0<5)
    (by decide : 2<5) (by decide) dy
  rw [Nat.pow_right_comm,Nat.pow_mod,r] at s
  exact (by decide : 24^5%101 ≠ 36) s

theorem largerThree {x y : Nat} (hy : 1 ≤ y) (e : 3^x = 5^y+2) :
    3^x = 27 ∧ 5^y = 25 := by
  have lt : y < 3 := Nat.lt_of_not_ge (fun h => notLargeFivePower h e)
  have hx : 1 ≤ x := by
    by_cases h : x = 0
    · rw [h,Nat.pow_zero] at e
      exact False.elim (Nat.noConfusion (Nat.succ.inj e))
    omega
  have div : 3 ∣ 3^x := Nat.pow_dvd_pow 3 hx
  have ne : y ≠ 1 := by intro t; rw [t,Nat.pow_one] at e; omega
  rw [show y=2 by omega] at e ⊢
  exact ⟨e,rfl⟩

end DoubleFactorial.Odd.Orders
#print axioms DoubleFactorial.Odd.Orders.largerThree



