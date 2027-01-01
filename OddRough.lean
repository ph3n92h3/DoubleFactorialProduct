import OddNear

/-! Transport whole prime powers through an arbitrary divisor of the Pell
    index when their primes cannot occur in any of its Lucas factors. -/
namespace DoubleFactorial.Odd.Lucas
open Uniform Rank Units

def Keeps (eligible : Nat → Prop) (x y : Nat) : Prop :=
  ∀ q, PrimeDivisor q → 1<q → q%2=1 → eligible q → ∀ e, q^e ∣ x → q^e ∣ y

def Avoids (eligible : Nat → Prop) (r : Nat) : Prop :=
  ∀ p, PrimeDivisor p → 1<p → p ∣ r → ∀ q, PrimeDivisor q → 1<q → q%2=1 →
    eligible q → q≠p ∧ ¬((p ∣ q-1 ∨ p ∣ q+1) ∧ 2*p≤q+1)

def Rough (P r : Nat) : Prop :=
  ∀ p, PrimeDivisor p → 1<p → p ∣ r → P<p

theorem Rough.avoids {P r : Nat} (rough : Rough P r) : Avoids (fun q => q≤P) r := by
  intro p pr i dv q _ _ _ l
  have := rough p pr i dv
  omega

theorem Keeps.mul {a b c d : Nat} {eligible : Nat → Prop} (pa : 0<a) (pc : 0<c)
    (f : Keeps eligible a b) (g : Keeps eligible c d) : Keeps eligible (a*c) (b*d) := by
  intro q pr h o l k u
  obtain ⟨i,x⟩ := exactAt pr h a pa
  obtain ⟨j,y⟩ := exactAt pr h c pc
  have ix := f q pr h o l i ((x.iff h).mpr (Nat.le_refl _))
  have jy := g q pr h o l j ((y.iff h).mpr (Nat.le_refl _))
  apply Nat.dvd_trans (Nat.pow_dvd_pow q (((x.mul y).iff h).mp u))
  rw [Nat.pow_add]; exact Nat.mul_dvd_mul ix jy

private theorem shrink {u F n w : Nat} (g : UnitEq F u 1) (l : 1<u) (big : 1<n)
    (sq : X F u 1 n*X F u 1 n=w+1) : F^n<w := by
  have lo := growth (D:=F) (u:=u) (v:=1) n
  have h := Nat.mul_le_mul lo lo
  rw [← Nat.mul_pow,sq] at h
  simp only [UnitEq,Nat.mul_one] at g
  rw [g] at h
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  have pf : 0<F := by
    have := Nat.mul_le_mul l l
    omega
  have h1 := Nat.pow_lt_pow_left (show F<F+1 by omega) (by omega : j+1≠0)
  have h2 := Nat.mul_le_mul_right F (Nat.le_of_lt h1)
  have h3 := Nat.one_lt_pow (by omega : j+1≠0) (by omega : 1<F+1)
  rw [Nat.pow_succ (F+1) (j+1),Nat.mul_add,Nat.mul_one] at h
  rw [Nat.pow_succ F (j+1)]
  omega

private theorem transferPrime {u F p w : Nat} {eligible : Nat → Prop}
    (g : UnitEq F u 1) (pr : PrimeDivisor p) (op : p%2=1)
    (safe : ∀ q, PrimeDivisor q → 1<q → q%2=1 → eligible q →
      q≠p ∧ ¬((p ∣ q-1 ∨ p ∣ q+1) ∧ 2*p≤q+1))
    (eq : w=F*(Y F u 1 p*Y F u 1 p)) : Keeps eligible w F := by
  intro q qr h o l k dv
  have co : q.Coprime (Y F u 1 p) := by
    apply (qr.2 _).resolve_left
    intro hit
    have a := safe q qr h o l
    by_cases d : q ∣ F
    · exact a.1 (common pr qr h g d hit)
    exact a.2 (rankSize g qr h o d op (rank g qr h pr hit))
  rw [eq] at dv
  exact ((co.mul_right co).pow_left _).dvd_of_dvd_mul_right dv

/-- A simultaneous descent, valid for a composite divisor r and even when
    the original unit is not fundamental. -/
theorem descendUnit {x u n w r : Nat} {eligible : Nat → Prop}
    (ex : Expansion x u n) (ev : 2 ∣ x) (ow : w%2=1) (sq : x*x=w+1)
    (big : 1<r) (dv : r ∣ n) (safe : Avoids eligible r) :
    ∃ F s, 1<s ∧ s*s=F+1 ∧ 0<F ∧ Keeps eligible w F ∧ F^r<w := by
  induction r using Nat.strongRecOn generalizing x n w with
  | ind r ih =>
    obtain ⟨hu,D,v,g,e⟩ := ex
    have odd := oddIndex (n:=n) g (by rw [← e]; omega)
    have or' : ¬2 ∣ r := fun h => odd (Nat.dvd_trans h dv)
    obtain ⟨p,hp,pr,j,rfl⟩ := indexPrime (n:=r) (by omega) big
    have op : p%2=1 := by
      by_cases a : 2 ∣ p
      · exact False.elim (or' (Nat.dvd_mul_right_of_dvd a j))
      omega
    have pj : 0<j := by
      by_cases a : j=0
      · rw [a,Nat.mul_zero] at big; omega
      omega
    obtain ⟨a,rfl⟩ := dv
    rw [Nat.mul_assoc] at e odd
    let k := j*a
    have pk : 0<k := by
      by_cases z : k=0
      · change ¬2 ∣ p*k at odd
        rw [z,Nat.mul_zero] at odd; omega
      omega
    let s := X D u v k
    let t := Y D u v k
    let F := D*(t*t)
    have gs : UnitEq F s 1 := by
      unfold UnitEq F
      rw [Nat.one_mul,Nat.mul_one]
      exact norm g _
    have hs : 1<s := Nat.lt_of_lt_of_le (Nat.one_lt_pow (by omega) hu) (growth k)
    have out : X F s 1 p=x := by
      rw [e,Nat.mul_comm p,(compose ..).1]
      exact (normalize D s t p).1.symm
    have id := norm gs p
    unfold UnitEq at id
    rw [out,sq] at id
    have rule : w=F*(Y F s 1 p*Y F s 1 p) := Nat.add_right_cancel id
    have keep := transferPrime gs pr op (safe p pr (by omega) (Nat.dvd_mul_right _ j)) rule
    have lt := shrink gs hs (by omega : 1<p) (by rw [out,sq])
    have of' := oddOfDvd (show F ∣ w from ⟨_,rule⟩) ow
    by_cases z : j=1
    · rw [z,Nat.mul_one]
      exact ⟨F,s,hs,by simpa [UnitEq] using gs,by omega,keep,lt⟩
    have even : 2 ∣ s := by
      have a := Cycle.squareMod s
      simp only [UnitEq,Nat.mul_one] at gs
      omega
    have subex : Expansion s u k := ⟨hu,D,v,g,rfl⟩
    have safe' : Avoids eligible j := fun l pl h d =>
      safe l pl h (Nat.dvd_mul_left_of_dvd d p)
    have low : j<p*j := by
      have := Nat.mul_lt_mul_of_pos_right (show 1<p by omega) pj
      omega
    obtain ⟨B,y,ly,gy,pos,f,h⟩ := ih j low subex even of' (by simpa [UnitEq] using gs)
      (by omega) (Nat.dvd_mul_right _ a) safe'
    refine ⟨B,y,ly,gy,pos,fun q qr h o m i t => f q qr h o m i (keep q qr h o m i t),?_⟩
    rw [Nat.mul_comm p,Nat.pow_mul]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_lt h) p) lt

theorem descend {x u n w r : Nat} {eligible : Nat → Prop}
    (ex : Expansion x u n) (ev : 2 ∣ x) (ow : w%2=1) (sq : x*x=w+1)
    (big : 1<r) (dv : r ∣ n) (safe : Avoids eligible r) :
    ∃ F, 0<F ∧ Keeps eligible w F ∧ F^r<w := by
  obtain ⟨F,_,_,_,pos,keep,lt⟩ := descendUnit ex ev ow sq big dv safe
  exact ⟨F,pos,keep,lt⟩

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.descend
