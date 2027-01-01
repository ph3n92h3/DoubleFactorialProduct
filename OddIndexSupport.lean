import OddRoughBlock

namespace DoubleFactorial.Odd.Lucas
open Uniform Cycle Rank

private theorem costPower {P m r : Nat} (hm : 0<m) (hp : 3≤P) (odd : P%2=1)
    (cost : df P^r<m^(3*P)) : ((P+1)/2)^r<m^12 := by
  let B := (P+1)/2
  let k := (B+1)/2
  have f : B^k≤df P := lastTerms (by unfold k B; omega) (by unfold B; omega)
  have cap : 3*P≤12*k := by unfold k B; omega
  have lt := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left f _) cost)
    (Nat.pow_le_pow_right hm cap)
  rw [Nat.pow_right_comm B, Nat.pow_mul] at lt
  apply Nat.lt_of_not_ge
  intro bad
  exact Nat.not_le_of_lt lt (Nat.pow_le_pow_left bad _)

theorem roughPower {b m P r u n : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (ex : Expansion (b+3) u n) (d : r ∣ n) (big : 1<r)
    (rough : Rough P r) (l : 3≤P) (o : P%2=1) :
    ((P+1)/2)^r<m^6 := by
  have hm := rep.2.2.2.2.1.1
  have a := costPower (by omega : 0<m) l o (roughPair rep ex d big rough (by omega) o)
  rw [show 12=6*2 by decide, Nat.pow_mul, Nat.pow_mul] at a
  exact Nat.lt_of_not_ge (fun bad => Nat.not_le_of_lt a (Nat.pow_le_pow_left bad _))

private theorem primeRough {P p : Nat} (pr : PrimeDivisor p) (gt : P<p) : Rough P p := by
  intro q _ big dv
  rw [primeEqual pr big dv]
  exact gt

theorem primePowerBound {b m p k u n : Nat} {xs : List Nat} (rep : Represents b 2 (m::xs))
    (ex : Expansion (b+3) u n) (pr : PrimeDivisor p) (odd : p%2=1) (big : 5≤p)
    (dv : p^k ∣ n) (pos : 0<k) : ((p-1)/2)^(p^k)<m^6 := by
  have rough : Rough (p-2) (p^k) := by
    intro q qr l d
    apply primeRough pr (by omega : p-2<p) q qr l
    exact (qr.2 p).elim id (fun h => False.elim
      (Nat.ne_of_gt l ((h.pow_right k).eq_one_of_dvd d)))
  rw [show p-1=p-2+1 by omega]
  exact roughPower rep ex dv (Nat.one_lt_pow (by omega) (by omega)) rough (by omega) (by omega)

/-- One position works for all primes, expansions and multiplicities.
    The integer P is arbitrary above the stated factorial threshold. -/
theorem smoothBlock {b d m P : Nat} {xs : List Nat} (rep : Represents b d (m::xs))
    (hp : 3≤P) (op : P%2=1) (fit : m^3≤df P) :
    ∃ i, 1≤i ∧ i<d ∧ ∀ u n, Expansion (b+2*i+1) u n →
      ∀ p, PrimeDivisor p → 1<p → p ∣ n → p≤P := by
  obtain ⟨i,lo,hi,key⟩ := roughBlock rep (by omega) op
  refine ⟨i,lo,hi,?_⟩
  intro u n ex p pr big dv
  apply Nat.le_of_not_gt
  intro gt
  have h := key u n p ex dv big (primeRough pr gt)
  rw [Nat.pow_mul] at h
  exact Nat.not_le_of_lt h (Nat.le_trans (Nat.pow_le_pow_left fit _)
    (Nat.pow_le_pow_right (pos P) (Nat.le_of_lt gt)))

/-- If the squarefree part is too small for a fundamental solution, a
    single index prime must pass all endpoint and support tests at once. -/
theorem jointPrime {b m D y : Nat} {xs : List Nat}
    (rep : Represents b 2 (m::xs)) (dv : df 13 ∣ value (m::xs))
    (eq : value (m::xs)=D*(y*y)) (free : Free D) (low : 1296*D≤m*m) :
    ∃ p, PrimeDivisor p ∧ 3≤p ∧ p%2=1 ∧ ((p-1)/2)^p<m^6 ∧
      Test p (b+2) 2 (m::xs) ∧ Test p (b+4) 2 (m::xs) ∧
      ∀ z, z ∣ value (m::xs) →
        (∀ q, PrimeDivisor q → 1<q → q ∣ z →
          q≠p ∧ ¬((p ∣ q-1 ∨ p ∣ q+1) ∧ 2*p≤q+1)) → z^p<value (m::xs) := by
  suffices ∃ n u, Expansion (b+3) u n ∧ n≠1 by
    obtain ⟨n,u,ex,ne⟩ := this
    have ob := rep.2.1
    have odd : ¬2 ∣ n := by
      obtain ⟨_,_,_,g,e⟩ := ex
      exact oddIndex g (by rw [← e]; omega)
    obtain ⟨p,hp,pr,d⟩ := indexPrime (n:=n) (by omega) (by omega)
    have op : p%2=1 := by
      by_cases e : 2 ∣ p
      · exact False.elim (odd (Nat.dvd_trans e d))
      omega
    obtain ⟨a,c⟩ := pairBoth rep dv ex pr (by omega) d
    refine ⟨p,pr,hp,op,?_,a,c,?_⟩
    · by_cases t : p=3
      · have := rep.2.2.2.2.1.1
        rw [t]
        exact Nat.lt_of_lt_of_le (by decide : ((3-1)/2)^3<3^6) (Nat.pow_le_pow_left this 6)
      simpa only [Nat.pow_one] using
        primePowerBound rep ex pr op (by omega) (k:=1) (by simpa only [Nat.pow_one] using d) (by decide)
    intro z divides avoid
    have ow := block_parity b 1
    rw [rep.2.2.2.2.2,ob] at ow
    have safe : Avoids (fun q => q ∣ z) p := by
      intro l _ big ldiv q qr hq _ hit
      rw [primeEqual pr big ldiv]
      exact avoid q qr hq hit
    obtain ⟨F,pf,keep,lt⟩ := descend ex (by omega) ow (pairSquare rep) (by omega) d safe
    have oz := oddOfDvd divides ow
    have zz : z ∣ F := by
      apply dividesOfAllOrders (by omega)
      intro q h qr hit
      obtain ⟨e,hv⟩ := exactAt qr h z (by omega)
      exact ⟨e,hv,keep q qr h (oddOfDvd hit oz) hit e
        (Nat.dvd_trans ((hv.iff h).mpr (Nat.le_refl _)) divides)⟩
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_dvd pf zz) _) lt
  apply Classical.byContradiction
  intro no
  have one := fundamentalOfFirst rep eq (fun n u e =>
    Classical.byContradiction (fun ne => no ⟨n,u,e,ne⟩))
  exact Nat.not_le_of_lt (quadraticPair rep one free) low

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.primePowerBound
#print axioms DoubleFactorial.Odd.Lucas.smoothBlock
#print axioms DoubleFactorial.Odd.Lucas.jointPrime
