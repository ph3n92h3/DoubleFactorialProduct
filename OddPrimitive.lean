import OddPrimeLayer

/-! Apply primitive divisors to an arbitrary adjacent pair, transferring
    exact multiplicities to the residual product whenever the prime
    cannot occur at another position. -/
namespace DoubleFactorial.Odd.Lucas
open Units Rank Uniform

private theorem awayFact {p j : Nat} (pr : PrimeDivisor p) (l : j<p) :
    p.Coprime (fact j) := by
  induction j with
  | zero => exact Nat.coprime_one_right _
  | succ j ih =>
    rw [fact]
    exact ((pr.2 _).resolve_left (fun h => Nat.not_le_of_lt l
      (Nat.le_of_dvd (by omega) h))).mul_right (ih (by omega))

theorem samePosition {b i j d q : Nat} (co : q.Coprime 2)
    (li : 1≤i) (hi : i≤d) (lj : 1≤j) (hj : j≤d) (bound : d≤q)
    (x : q ∣ b+2*i) (y : q ∣ b+2*j) : i=j := by
  have aux : ∀ a t, 1≤a → t≤d → q ∣ b+2*a → q ∣ b+2*t → t≤a := by
    intro a t la ht u v
    apply Nat.le_of_not_gt
    intro lt
    rw [show b+2*t=b+2*a+2*(t-a) by omega] at v
    have := Nat.le_of_dvd (by omega : 0<t-a) (co.dvd_of_dvd_mul_left ((Nat.dvd_add_right u).mp v))
    omega
  exact Nat.le_antisymm (aux j i lj hi y x) (aux i j li hj x y)

theorem transfer {q b d z k : Nat} (qr : PrimeDivisor q) (oq : q%2=1)
    (big : 1<q) (bd : d≤q) (inside : Four.InBlock b d z) (hit : q ∣ z)
    (power : q^k ∣ block b d) : q^k ∣ z := by
  by_cases h : k=0
  · rw [h,Nat.pow_zero]; exact Nat.one_dvd _
  obtain ⟨i,l,r,rfl⟩ := inside
  have co := ((Orders.two.2 q).resolve_left (by omega)).symm
  have req : Required (block b d) d (q^k) := by
    refine ⟨q,0,k,qr,co,rfl,by simpa using power,?_⟩
    rw [Nat.pow_one]
    intro dv
    have := (awayFact qr (by omega : d-1<q)).eq_one_of_dvd dv
    omega
  obtain ⟨a,ha,t⟩ := slot (by omega : 1≤d) (Nat.le_refl _) req
  rw [show ((b+2*d : Nat) : Int)-2*(a : Int) = ↑(b+2*(d-a) : Nat) by omega] at t
  have v := Int.ofNat_dvd.mp t
  have w := Nat.dvd_trans (Nat.pow_dvd_pow q (by omega : 1≤k)) v
  rw [Nat.pow_one] at w
  rw [samePosition co l r (by omega : 1≤d-a) (by omega) bd hit w]
  exact v

/-- Arithmetic tests on the original product alone. The two sides of
    a nontrivial odd Pell power require separate primes for p ≥ 5. -/
def Test (p z d : Nat) (ys : List Nat) :=
  ∃ q e, PrimeDivisor q ∧ 1<q ∧ q%2=1 ∧
    (p ∣ q-1 ∨ p ∣ q+1) ∧ 2*p≤q+1 ∧ 0<e ∧
    q^(2*e) ∣ z ∧ df q^(2*e) ∣ value ys ∧
    (d≤q → total q ys=2*e)

theorem propagate {b d z z' F u p : Nat} {ys : List Nat}
    (rep : Represents b d ys) (inside : Four.InBlock b d z)
    (near : z'=z+2 ∨ z=z'+2) (op : p%2=1) (g : UnitEq F u 1)
    (w : Witness F u p z (z*z')) : Test p z d ys := by
  obtain ⟨q,e,pr,hq,oq,hit,f,order,pe,ex⟩ := w
  have size := rankSize g pr hq oq f op order
  have co : q.Coprime z' := by
    apply (pr.2 _).resolve_left
    intro h
    have t : q ∣ 2 := by
      rcases near with rfl|rfl
      · exact (Nat.dvd_add_right hit).mp h
      exact (Nat.dvd_add_right h).mp hit
    have := Nat.le_of_dvd (by decide : 0<2) t
    omega
  have pow := (co.pow_left (2*e)).dvd_of_dvd_mul_right ((ex.iff hq).mpr (Nat.le_refl _))
  have dv := Nat.dvd_trans pow (Four.term inside)
  have ch := rep.2.2.2.2.1
  have eq := rep.2.2.2.2.2
  rw [eq] at dv
  refine ⟨q,e,pr,hq,oq,size.1,size.2,pe,pow,?_,?_⟩
  · exact (primePowerIff (w:=value ys) pr oq hq ch (by decide : 0<1)
      (by rw [Nat.pow_one]) _).mp dv
  intro bd
  have vx := valueExact pr oq hq ch
  refine Nat.le_antisymm ?_ ((vx.iff hq).mp dv)
  have all : q^(total q ys) ∣ block b d := by rw [eq]; exact (vx.iff hq).mpr (Nat.le_refl _)
  exact (ex.iff hq).mp (Nat.dvd_mul_right_of_dvd (transfer pr oq hq bd inside hit all) _)

/-- Both signs are tested against the same prime power. No squarefree
    normalization or minimality of the generating unit is required. -/
theorem blockPower {b d i n p u k : Nat} {ys : List Nat}
    (rep : Represents b d ys) (lo : 1≤i) (hi : i<d)
    (h : Expansion (b+2*i+1) u n) (pr : PrimeDivisor p) (big : 1<p) (dv : p^(k+1) ∣ n) :
    let l := Test (p^(k+1)) (b+2*i) d ys
    let r := Test (p^(k+1)) (b+2*i+2) d ys
    (l ∨ r) ∧ (5≤p ∨ 0<k ∨ df 13 ∣ (b+2*i)*(b+2*i+2) → l ∧ r) := by
  obtain ⟨hu,D,v,g,ex⟩ := h
  have ob := rep.2.1
  have odd := oddIndex (n:=n) g (by rw [← ex]; omega)
  have opw : p^(k+1)%2=1 := by
    have : ¬2 ∣ p^(k+1) := fun a => odd (Nat.dvd_trans a dv)
    omega
  have op : p%2=1 := by
    rw [Nat.pow_succ] at opw
    by_cases e : 2 ∣ p
    · have := Nat.dvd_mul_left_of_dvd e (p^k); omega
    omega
  obtain ⟨j,rfl⟩ := dv
  have pj : 0<j := by
    by_cases e : j=0
    · rw [e,Nat.mul_zero] at odd; omega
    omega
  let x := X D u v j
  let t := Y D u v j
  let A := D*(t*t)
  have gx : UnitEq A x 1 := by simpa [UnitEq,A,x,t] using norm g j
  have hx : 1<x := Nat.lt_of_lt_of_le (Nat.one_lt_pow (by omega) hu) (growth j)
  have eq : X A x 1 (p^(k+1))=b+2*i+1 := by
    rw [ex,Nat.mul_comm _ j,(compose ..).1]
    exact (normalize D x t _).1.symm
  obtain ⟨one,both⟩ := stepPower gx hx pr big op (a:=b+2*i) (by omega) eq
  have left := propagate rep (show Four.InBlock b d (b+2*i) from ⟨i,lo,by omega,rfl⟩)
    (Or.inl (rfl : b+2*i+2=b+2*i+2)) opw gx
  have right : Witness A x (p^(k+1)) (b+2*i+2) ((b+2*i)*(b+2*i+2)) →
      Test (p^(k+1)) (b+2*i+2) d ys := by
    intro w
    rw [Nat.mul_comm (b+2*i)] at w
    exact propagate rep ⟨i+1,by omega,by omega,by omega⟩ (Or.inr rfl) opw gx w
  exact ⟨one.imp left right,fun c => ⟨left (both c).1,right (both c).2⟩⟩

/-- Every odd prime divisor of the index forces a new prime in an endpoint.
    The position of the pair is arbitrary and p may vary with the solution. -/
theorem blockTest {b d i n p u : Nat} {ys : List Nat}
    (rep : Represents b d ys) (lo : 1≤i) (hi : i<d)
    (h : Expansion (b+2*i+1) u n) (pr : PrimeDivisor p) (big : 1<p) (dv : p ∣ n) :
    let l := Test p (b+2*i) d ys
    let r := Test p (b+2*i+2) d ys
    (l ∨ r) ∧ (5≤p → l ∧ r) := by
  have z := blockPower (k:=0) rep lo hi h pr big (by rwa [Nat.pow_one])
  rw [show p^(0+1)=p from Nat.pow_one p] at z
  exact ⟨z.1,fun l => z.2 (.inl l)⟩

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.blockTest
#print axioms DoubleFactorial.Odd.Lucas.blockPower
