import OddPeriod

/-! Count the cells of a subtractive continued fraction by divisors of the
    denominator. Fixing a root gives a canonical factorization of each q. -/
namespace DoubleFactorial.Odd.Cycle

def Free (D : Nat) : Prop := ∀ h, 1<h → ¬h*h ∣ D

private theorem twoFree {D q a k r δ h : Nat} (eq : D=r*r+δ)
    (md : D%4=3) (free : Free D) (ref : Valid r δ ⟨q,a,k⟩)
    (dv : h*h ∣ q) (hx : h ∣ 2*(a+r*(q-1))) : h≤1 := by
  let u := a+r*(q-1)
  have ⟨pq,_,_,e⟩ := ref
  dsimp at pq e
  have j : u+r=a+q*r := by
    unfold u
    rw [Nat.mul_sub,Nat.mul_one,Nat.add_assoc,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ pq)] <;> try ac_rfl
  have id : u*u+q*(k+2*r*r)=D+q*(2*a*r+q*r*r) := by
    have z := congrArg (fun x => x*x) j
    grind
  have no : ¬4 ∣ q := by
    intro fq
    have i := congrArg (fun n => n%4) id
    have z := Nat.mod_eq_zero_of_dvd fq
    rw [Nat.add_mod,Nat.add_mod D,Nat.mul_mod q,Nat.mul_mod q,z,md,Nat.mul_mod u] at i
    rcases (show u%4=0 ∨ u%4=1 ∨ u%4=2 ∨ u%4=3 by omega) with v|v|v|v <;>
      rw [v] at i <;> simp at i
  have co : Nat.Coprime 2 h := (Orders.two.2 h).resolve_left
    (fun f => no (Nat.dvd_trans (Nat.mul_dvd_mul f f) dv))
  have hu : h ∣ u := co.symm.dvd_of_dvd_mul_left hx
  have hd : h*h ∣ D := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right_of_dvd dv (2*a*r+q*r*r))).mp
    rw [← id]
    exact Nat.dvd_add (Nat.mul_dvd_mul hu hu) (Nat.dvd_mul_right_of_dvd dv _)
  exact Nat.le_of_not_gt (fun gt => free _ gt hd)

private theorem factor {D q a k t l r δ : Nat} (eq : D=r*r+δ)
    (md : D%4=3) (free : Free D) (ref : Valid r δ ⟨q,a,k⟩)
    (v : Valid r δ ⟨q,t,l⟩) :
    ∃ g b, 0<g ∧ 0<b ∧ g*b=q ∧ g.Coprime b ∧
      g ∣ t+q*a-a ∧ b ∣ t+(a+2*r*(q-1)) := by
  obtain ⟨pq,_,_,s⟩ := v
  have z := ref.2.2.2
  dsimp at pq s z
  let x := t+q*a-a
  let y := t+(a+2*r*(q-1))
  have ex : x+a=t+q*a := Nat.sub_add_cancel
    (Nat.le_trans (Nat.le_mul_of_pos_left _ pq) (Nat.le_add_left _ _))
  have ey : y+2*r=t+a+2*r*q := by
    unfold y
    rw [Nat.mul_sub,Nat.mul_one,← Nat.add_assoc,
      Nat.add_assoc (t+a),Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ pq)]
  have prod : x*y+q*(l+2*r*a) = q*(k+2*r*t+a*y) := by grind
  have dv : q ∣ x*y := (Nat.dvd_add_left (Nat.dvd_mul_right _ (l+2*r*a))).mp
    (by rw [prod]; exact Nat.dvd_mul_right ..)
  let g := Nat.gcd q x
  let b := q/g
  have pg : 0<g := Nat.gcd_pos_of_pos_left _ pq
  have eqn : g*b=q := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have pb : 0<b := Nat.div_gcd_pos_of_pos_left _ pq
  have gx : g ∣ x := Nat.gcd_dvd_right _ _
  have by' : b ∣ y := by
    have co : b.Coprime (x/g) := Nat.coprime_div_gcd_div_gcd pg
    apply co.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left pg
    rw [eqn,← Nat.mul_assoc,Nat.mul_div_cancel' gx]
    exact dv
  refine ⟨g,b,pg,pb,eqn,?_,gx,by'⟩
  let h := Nat.gcd g b
  have hg : h ∣ g := Nat.gcd_dvd_left _ _
  have hb : h ∣ b := Nat.gcd_dvd_right _ _
  have hx := Nat.dvd_trans hg gx
  have hy := Nat.dvd_trans hb by'
  have hh : h*h ∣ q := by rw [← eqn]; exact Nat.mul_dvd_mul hg hb
  have hd : h ∣ q := Nat.dvd_trans (Nat.dvd_mul_right _ h) hh
  have hz : h ∣ 2*(a+r*(q-1)) := by
    apply (Nat.dvd_add_right hx).mp
    have id : x+2*(a+r*(q-1))=y+q*a := by unfold y; grind
    rw [id]; exact Nat.dvd_add hy (Nat.dvd_mul_right_of_dvd hd _)
  have lo : 0<h := Nat.gcd_pos_of_pos_left _ pg
  have hi := twoFree eq md free ref hh hz
  change h=1
  omega

structure Triple where
  a : Nat
  b : Nat
  c : Nat

def Triple.Fits (z : Triple) (N : Nat) :=
  0<z.a ∧ 0<z.b ∧ 0<z.c ∧ z.a*z.b*z.c≤N

private noncomputable def pivot (r δ q : Nat) : Nat := by
  classical
  exact if h : ∃ a k, Valid r δ ⟨q,a,k⟩ then h.choose else 0

def Match (r δ : Nat) (s : Cell) (z : Triple) : Prop :=
  let a := pivot r δ s.q
  z.a*z.b=s.q ∧ z.c=s.m/s.q ∧ z.a.Coprime z.b ∧
    z.a ∣ s.m+s.q*a-a ∧ z.b ∣ s.m+(a+2*r*(s.q-1))

theorem matchExists {D r δ : Nat} (eq : D=r*r+δ) (md : D%4=3) (free : Free D)
    {s : Cell} (v : Valid r δ s) : ∃ z, z.Fits (2*r) ∧ Match r δ s z := by
  have ex : ∃ a k, Valid r δ ⟨s.q,a,k⟩ := ⟨s.m,s.k,v⟩
  have ref : ∃ k, Valid r δ ⟨s.q,pivot r δ s.q,k⟩ := by
    unfold pivot; rw [dite_eq_left ex]; exact ex.choose_spec
  obtain ⟨k,hk⟩ := ref
  obtain ⟨a,b,pa,pb,e,co,x,y⟩ := factor eq md free hk v
  refine ⟨⟨a,b,s.m/s.q⟩,⟨pa,pb,Nat.div_pos v.2.1 v.1,?_⟩,e,rfl,co,x,y⟩
  change a*b*(s.m/s.q)≤2*r
  rw [e]
  exact Nat.le_trans (Nat.mul_div_le _ _) v.2.2.1

private theorem matchLE {r δ : Nat} {s t : Cell} {z : Triple}
    (v : Valid r δ s) (l : Match r δ s z) (h : Match r δ t z) : t.m≤s.m := by
  obtain ⟨p,c,o,x,y⟩ := l
  obtain ⟨q,k,_,u,w⟩ := h
  have e := q.symm.trans p
  rw [e] at k u w
  let a := pivot r δ s.q
  have aa := Nat.le_mul_of_pos_left a v.1
  have pp := v.1
  apply Nat.le_of_not_gt
  intro lt
  have dv : s.q ∣ t.m-s.m := by
    rw [← p]
    apply o.mul_dvd_of_dvd_of_dvd
    · have hx := Nat.dvd_sub u x
      change z.a ∣ (t.m+s.q*a-a)-(s.m+s.q*a-a) at hx
      rwa [show (t.m+s.q*a-a)-(s.m+s.q*a-a)=t.m-s.m by omega] at hx
    have hy := Nat.dvd_sub w y
    simpa only [Nat.add_sub_add_right] using hy
  have le := Nat.le_of_dvd (by omega : 0<t.m-s.m) dv
  have f := Nat.mod_add_div t.m s.q
  rw [← k,c] at f
  have := Nat.mod_add_div s.m s.q
  have := Nat.mod_lt t.m pp
  omega

theorem matchUnique {r δ : Nat} {s t : Cell} {z : Triple}
    (v : Valid r δ s) (w : Valid r δ t) (l : Match r δ s z) (h : Match r δ t z) :
    s=t := uniquePair v w (l.1.symm.trans h.1)
      (Nat.le_antisymm (matchLE w h l) (matchLE v l h))

end DoubleFactorial.Odd.Cycle
#print axioms DoubleFactorial.Odd.Cycle.matchUnique
