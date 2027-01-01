import OddCycle

/-! Continuants along the reversible walk and the height of a positive unit. -/
namespace DoubleFactorial.Odd.Cycle
open Units

def Norm (r : Nat) (s : Cell) (c d : Nat) : Prop :=
  s.q*d*d+2*s.m*c*d = s.k*c*c+2*r*c*d+1 ∨
  s.q*d*d+2*s.m*c*d+1 = s.k*c*c+2*r*c*d

private theorem shift {r q m k j l c d : Nat} (a : m=j+q) (b : 2*r+l=k+m+j)
    (h : Norm r ⟨q,m,k⟩ c d) : Norm r ⟨q,j,l⟩ c (c+d) := by
  subst m
  have e := congrArg (fun z => z*c*c) b
  simp only [Norm] at *
  rcases h with h|h
  · left; grind
  · right; grind

private theorem flip {r q j l u c d : Nat} (a : u+j=2*r)
    (h : Norm r ⟨q,j,l⟩ c d) : Norm r ⟨l,u,q⟩ d c := by
  have e := congrArg (fun z => z*c*d) a
  simp only [Norm] at *
  rcases h with h|h
  · right; grind
  · left; grind

theorem tracked {r δ : Nat} (hd : 0<δ) (top : δ≤2*r)
    (P : Nat → Cell → Nat → Nat → Prop)
    (start : P 0 (walk r δ 0) 0 1)
    (move : ∀ i s c d, s=walk r δ i → Valid r δ s → P i s c d →
      P (i+1) (advance r s) (if s.q≤s.m-s.q then c else c+d)
        (if s.q≤s.m-s.q then c+d else c)) (n : Nat) :
    ∃ c d, Norm r (walk r δ n) c d ∧ 0<c+d ∧ P n (walk r δ n) c d ∧
      (0<n → 2*r<(walk r δ n).q+(walk r δ n).m → 0<c) := by
  induction n with
  | zero => exact ⟨0,1,Or.inl (by simp [walk]),by decide,start,by omega⟩
  | succ n ih =>
    obtain ⟨c,d,h,p,w,_⟩ := ih
    have v := valid hd top n
    have t := (step hd top v).2
    have e := (shiftData hd v).1
    have next := move _ _ _ _ rfl v w
    rw [walk]
    generalize walk r δ n=s at *
    rcases s with ⟨q,m,k⟩
    simp only [Valid] at v
    dsimp at e
    have sh := shift (j:=m-q) (by omega) e h
    by_cases a : q≤m-q
    · refine ⟨c,c+d,?_,by omega,by simpa only [a,ite_true] using next,?_⟩
      · simpa [advance, a] using sh
      · intro _ b
        have := t.mp b
        dsimp at this
        omega
    · refine ⟨c+d,c,?_,by omega,by simpa only [a,ite_false] using next,fun _ _ => p⟩
      simp only [advance, a]
      exact flip (by omega) sh

theorem continuants {r δ : Nat} (hd : 0<δ) (top : δ≤2*r) (n : Nat) :
    ∃ c d, Norm r (walk r δ n) c d ∧ 0<c+d ∧ c+d≤2^n ∧
      (0<n → 2*r<(walk r δ n).q+(walk r δ n).m → 0<c) := by
  apply tracked hd top (fun i _ c d => c+d≤2^i) (by decide) _ n
  intro i s c d _ _ h
  rw [Nat.pow_succ]
  split <;> omega

theorem squareMod (a : Nat) : a*a%4=a%2 := by
  have e : a=2*(a/2) ∨ a=2*(a/2)+1 := by omega
  rcases e with h|h
  · have g : a*a=4*((a/2)*(a/2)) := by rw [h] <;> simp <;> grind
    omega
  · have g : a*a=4*((a/2)*(a/2)+a/2)+1 := by
      generalize a/2=b at *
      rw [h]
      grind
    omega

private theorem root (D : Nat) : ∃ r, r*r≤D ∧ D<(r+1)*(r+1) := by
  induction D with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ D ih =>
    obtain ⟨r,a,b⟩ := ih
    by_cases h : D+1<(r+1)*(r+1)
    · exact ⟨r,by omega,h⟩
    · refine ⟨r+1,by omega,?_⟩
      rw [Nat.succ_mul (r+1),Nat.mul_succ]
      omega

theorem splitRoot {D : Nat} (modD : D%4=3) :
    ∃ r δ, 0<r ∧ 0<δ ∧ δ≤2*r ∧ D=r*r+δ := by
  obtain ⟨r,a,b⟩ := root D
  have := squareMod r
  rw [Nat.succ_mul,Nat.mul_succ] at b
  refine ⟨r,D-r*r,?_,by omega,by omega,by omega⟩
  apply Nat.pos_of_ne_zero
  intro h
  rw [h] at b
  omega

private theorem height {D r δ n c d : Nat} (pr : 0<r) (pd : 0<δ) (eq : D=r*r+δ)
    (t : n≤2*r*r+r) (w : c+d≤2^n) : 2*(r*c+d)≤3^(2*D) := by
  have hb : r≤2^r := by
    have : r+1≤2^r := by
      clear pr t eq
      induction r with
      | zero => exact Nat.le_refl _
      | succ r ih => rw [Nat.pow_succ]; omega
    omega
  have small : 2*r≤r*r+1 := by
    clear pr hb t eq
    cases r with
    | zero => decide
    | succ k => rw [Nat.succ_mul k (k+1),Nat.mul_succ k k]; omega
  rw [Nat.mul_assoc] at t
  have := Nat.mul_le_mul_left d pr
  calc
    _ ≤ 2*(r*(c+d)) := Nat.mul_le_mul_left _ (by rw [Nat.mul_add,Nat.mul_comm r d]; omega)
    _ ≤ 2*(2^r * 2^n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hb w)
    _ = 2^(r+n+1) := by rw [Nat.pow_succ',Nat.pow_add]
    _ ≤ 2^(3*D) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 3^(2*D) := by rw [Nat.pow_mul,Nat.pow_mul]; exact Nat.pow_le_pow_left (by decide) _

theorem normUnit {D r δ c d : Nat} (modD : D%4=3) (eq : D=r*r+δ)
    (h : Norm r (walk r δ 0) c d) : UnitEq D (r*c+d) c := by
  rw [walk] at h
  simp only [Norm] at h
  rcases h with h|h
  · unfold UnitEq
    rw [eq]
    grind
  · have bad : (r*c+d)*(r*c+d)+1=D*(c*c) := by rw [eq]; grind
    have m := congrArg (fun z => z%4) bad
    change ((r*c+d)*(r*c+d)+1)%4=D*(c*c)%4 at m
    rw [Nat.add_mod,squareMod,Nat.mul_mod D,modD,squareMod] at m
    rcases (show c%2=0 ∨ c%2=1 by omega) with e|e <;> rw [e] at m <;> omega

theorem unitOfReturn {D r δ n : Nat} (modD : D%4=3) (pd : 0<δ)
    (top : δ≤2*r) (eq : D=r*r+δ) (pn : 0<n) (ret : walk r δ n=walk r δ 0) :
    ∃ c d, 0<c ∧ c+d≤2^n ∧ UnitEq D (r*c+d) c := by
  obtain ⟨c,d,h,_,w,pos⟩ := continuants pd top n
  rw [ret] at h pos
  rw [walk] at pos
  have pc := pos pn (by dsimp; omega)
  exact ⟨c,d,pc,w,normUnit modD eq h⟩

/-- A short positive solution, with the same bound for every D ≡ 3 mod 4. -/
theorem shortUnit {D : Nat} (modD : D%4=3) :
    ∃ s t, 0<t ∧ UnitEq D s t ∧ 2*s≤3^(2*D) := by
  obtain ⟨r,δ,pr,pd,top,eq⟩ := splitRoot modD
  obtain ⟨n,pn,t,ret⟩ := period pd top
  obtain ⟨c,d,pc,w,g⟩ := unitOfReturn modD pd top eq pn ret
  exact ⟨r*c+d,c,pc,g,height pr pd eq t w⟩

theorem smallUnit {D : Nat} (modD : D%4=3) :
    ∃ s t, 0<t ∧ UnitEq D s t ∧ s≤3^(2*D) := by
  obtain ⟨s,t,p,g,h⟩ := shortUnit modD
  exact ⟨s,t,p,g,by omega⟩

end DoubleFactorial.Odd.Cycle
