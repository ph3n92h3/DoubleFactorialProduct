import OddIndex

/-! A local obstruction at every prime, with no restriction on the size of the square class. -/
namespace DoubleFactorial.Odd
open Units

/-- s is the first coordinate of a positive solution to the same Pell equation
    as the centre of a pair of product w. -/
def Companion (w s : Nat) : Prop :=
  ∃ D y t : Nat, 0<D ∧ 0<y ∧ 0<t ∧ w=D*(y*y) ∧ UnitEq D s t

namespace Uniform

private theorem oddIndex {D u v n : Nat} (g : UnitEq D u v) (e : 2 ∣ X D u v n) :
    ¬2 ∣ n := by
  rintro ⟨m,rfl⟩
  rw [Nat.two_mul,(Units.add D u v m m).1,norm g m,Nat.mul_assoc D] at e
  omega

private theorem dividesOdd (D s t n : Nat) (o : ¬2 ∣ n) : s ∣ X D s t n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => exact False.elim (o (Nat.dvd_zero _))
    | 1 => simp [X,power]
    | n+2 =>
      rw [stepX,stepY]
      apply Nat.dvd_add (Nat.dvd_mul_right _ _)
      exact Nat.dvd_mul_left_of_dvd (Nat.dvd_add
        (Nat.dvd_mul_left_of_dvd (ih n (by omega) (by omega)) _) (Nat.dvd_mul_right _ _)) _

/-- All positive Pell companions are coprime to the product of the two terms.
    The companion need not divide the centre and need not be fundamental. -/
theorem companionCoprime {x w s : Nat} (ev : 2 ∣ x) (eq : x*x=w+1)
    (mate : Companion w s) : w.Coprime s := by
  obtain ⟨D,y,t,p,_,r,f,h⟩ := mate
  obtain ⟨u,v,hu,_,g,_,_,minU⟩ := leastUnit p h r
  have nx : UnitEq D x y := by unfold UnitEq; rw [eq,f]
  obtain ⟨n,ex,ey⟩ := generate g nx hu minU
  obtain ⟨j,es,et⟩ := generate g h hu minU
  have oe := ev
  rw [ex] at oe
  have d := dividesOdd D s t n (oddIndex g oe)
  have same : X D s t n=X D x y j := by
    rw [es,et,ex,ey,← (compose D u v j n).1,← (compose D u v n j).1,Nat.mul_comm j n]
  obtain ⟨z,ez⟩ := (linear D x y j).1
  rw [same,ez,← f] at d
  have co : w.Coprime x := by
    have l : w.Coprime (x*x) := by
      rw [eq]
      unfold Nat.Coprime
      rw [Nat.gcd_rec,show (w+1)%w=1%w by rw [Nat.add_mod_left],← Nat.gcd_rec]
      exact Nat.gcd_one_right _
    exact l.coprime_dvd_right (Nat.dvd_mul_right _ _)
  apply Nat.Coprime.coprime_dvd_right d
  unfold Nat.Coprime
  rw [Nat.mul_comm w z,Nat.gcd_add_mul_right_right]
  exact co.pow_right _

/-- At length two one companion is tested against *every* p!! with p | W. -/
theorem pairCompanion {b p s : Nat} {xs : List Nat} (rep : Represents b 2 xs)
    (mate : Companion (value xs) s) (pr : PrimeDivisor p) (odd : p%2=1)
    (big : 1<p) (dv : p ∣ value xs) : (df p).Coprime s := by
  have ob := rep.2.1
  have co := companionCoprime (by omega) (pairSquare rep) mate
  have le := (primePowerIff (w:=value xs) pr odd big rep.2.2.2.2.1 (by decide : 0<1)
    (by rw [Nat.pow_one]) 1).mp (by rw [Nat.pow_one]; exact dv)
  rw [Nat.pow_one] at le
  exact (co.symm.coprime_dvd_right le).symm

private theorem findTerm {q b d : Nat} (pr : PrimeDivisor q) (big : 1<q)
    (h : q ∣ block b d) : ∃ j, 1≤j ∧ j≤d ∧ q ∣ b+2*j := by
  induction d with
  | zero => have := Nat.dvd_one.mp h; omega
  | succ d ih =>
    rw [block] at h
    rcases pr.2 (b+2*(d+1)) with pos|co
    · exact ⟨d+1,by omega,Nat.le_refl _,pos⟩
    obtain ⟨j,lo,hi,dv⟩ := ih (co.dvd_of_dvd_mul_left h)
    exact ⟨j,lo,by omega,dv⟩

/-- Each smaller odd prime forces a position at which it must be absent
    from every companion. Positions are allowed to vary with q. -/
theorem localObstruction {b d p q : Nat} {xs : List Nat} (rep : Represents b d xs)
    (pr : PrimeDivisor p) (odd : p%2=1) (big : 1<p) (dv : p ∣ block b d)
    (qr : PrimeDivisor q) (oq : q%2=1) (bq : 1<q) (le : q≤p) :
    ∃ i, 1≤i ∧ i<d ∧ q ∣ (b+2*i)*(b+2*i+2) ∧
      ∀ s, Companion ((b+2*i)*(b+2*i+2)) s → q.Coprime s := by
  have ob := rep.2.1
  have hd := rep.2.2.1
  have inc := (primePowerIff (w:=block b d) pr odd big rep.2.2.2.2.1 (by decide : 0<1)
    (by rw [Nat.pow_one,rep.2.2.2.2.2]) 1).mp (by rw [Nat.pow_one]; exact dv)
  rw [Nat.pow_one] at inc
  obtain ⟨j,lo,hi,h⟩ := findTerm qr bq (Nat.dvd_trans (element oq odd le) inc)
  have localHit : ∃ i, 1≤i ∧ i<d ∧ q ∣ (b+2*i)*(b+2*i+2) := by
    by_cases endpt : j=d
    · refine ⟨d-1,by omega,by omega,Nat.dvd_mul_left_of_dvd ?_ _⟩
      rw [show b+2*(d-1)+2=b+2*j by omega]
      exact h
    exact ⟨j,lo,by omega,Nat.dvd_mul_right_of_dvd h _⟩
  obtain ⟨i,li,ui,f⟩ := localHit
  refine ⟨i,li,ui,f,?_⟩
  intro s mate
  have e : (b+2*i+1)*(b+2*i+1)=(b+2*i)*(b+2*i+2)+1 := by grind
  have co := companionCoprime (by omega) e mate
  exact (co.symm.coprime_dvd_right f).symm

end Uniform
end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.Uniform.companionCoprime
#print axioms DoubleFactorial.Odd.Uniform.localObstruction
