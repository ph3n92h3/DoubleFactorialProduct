import OddClasses

/-! A reversible subtractive continued fraction for √(r²+δ)+r. -/
namespace DoubleFactorial.Odd.Cycle

structure Cell where
  q : Nat
  m : Nat
  k : Nat

def Valid (r δ : Nat) (s : Cell) : Prop :=
  0<s.q ∧ s.q≤s.m ∧ s.m≤2*r ∧ s.q*s.k+s.m*s.m=δ+2*r*s.m

def advance (r : Nat) (s : Cell) : Cell :=
  let j := s.m-s.q
  let l := s.k+s.m+j-2*r
  if s.q≤j then ⟨s.q,j,l⟩ else ⟨l,2*r-j,s.q⟩

theorem shiftData {r δ q m k : Nat} (hd : 0<δ) (v : Valid r δ ⟨q,m,k⟩) :
    let j := m-q
    let l := k+m+j-2*r
    2*r+l=k+m+j ∧ q*l+j*j=δ+2*r*j := by
  obtain ⟨_,a,b,e⟩ := v
  dsimp at *
  let j := m-q
  have mj : m=j+q := by omega
  have eq : q*(k+m+j)+j*j=δ+2*r*j+q*(2*r) := by
    rw [mj] at e ⊢
    grind
  have pos : 2*r<k+m+j := by
    apply Nat.lt_of_not_ge
    intro bad
    have := Nat.mul_le_mul_left q bad
    have := Nat.mul_le_mul_right j (show j≤2*r by omega)
    omega
  have eq' : k+m+j=2*r+(k+m+j-2*r) := by omega
  rw [eq', Nat.mul_add] at eq
  dsimp only [j] at eq
  omega

theorem step {r δ : Nat} (hd : 0<δ) (top : δ≤2*r) {s : Cell} (v : Valid r δ s) :
    Valid r δ (advance r s) ∧
    (2*r<(advance r s).q+(advance r s).m ↔ s.m-s.q<s.q) := by
  rcases s with ⟨q,m,k⟩
  obtain ⟨_,e⟩ := shiftData hd v
  obtain ⟨pq,a,b,_⟩ := v
  simp only [advance, Valid] at *
  split
  · simp only
    omega
  · simp only
    let j := m-q
    let l := k+m+j-2*r
    let u := 2*r-j
    have su : u+j=2*r := by omega
    have eq : q*l=δ+j*u := by
      change q*l+j*j=δ+2*r*j at e
      rw [← su, Nat.add_mul, Nat.mul_comm u] at e
      omega
    have lo : j<l := by
      apply Nat.lt_of_not_ge
      intro h
      have := Nat.mul_le_mul h (show q≤u by omega)
      rw [Nat.mul_comm l] at this
      omega
    have hi : l≤u := by
      apply Nat.le_of_not_gt
      intro h
      have := Nat.mul_le_mul (show j+1≤q by omega) h
      simp only [Nat.succ_mul, Nat.mul_succ] at this
      omega
    have eq₂ : l*q+u*u=δ+2*r*u := by
      rw [← su,Nat.add_mul,Nat.mul_comm l,eq]
      omega
    dsimp only [u,l,j] at eq₂
    omega

theorem injective {r δ : Nat} (hd : 0<δ) (top : δ≤2*r) {s t : Cell}
    (vs : Valid r δ s) (vt : Valid r δ t) (e : advance r s=advance r t) : s=t := by
  rcases s with ⟨q,m,k⟩
  rcases t with ⟨Q,M,K⟩
  have a := (step hd top vs).2
  rw [e] at a
  have iff := a.symm.trans (step hd top vt).2
  have h := (shiftData hd vs).1
  have H := (shiftData hd vt).1
  simp only [Valid,advance,Cell.mk.injEq] at vs vt iff e ⊢
  split at e <;> split at e <;> simp only [Cell.mk.injEq] at e <;> omega

def walk (r δ : Nat) : Nat → Cell
  | 0 => ⟨1,2*r,δ⟩
  | i+1 => advance r (walk r δ i)

theorem valid {r δ : Nat} (hd : 0<δ) (top : δ≤2*r) (i : Nat) :
    Valid r δ (walk r δ i) := by
  induction i with
  | zero => simp only [walk,Valid,Nat.one_mul]; exact ⟨by omega,by omega,by omega,trivial⟩
  | succ _ ih => exact (step hd top ih).1

private def code (s : Cell) := (s.m-1)*s.m/2+s.q

private theorem band {r δ : Nat} {s : Cell} (v : Valid r δ s) :
    (s.m-1)*s.m<2*code s ∧ 2*code s≤s.m*(s.m+1) := by
  have := Nat.mul_le_mul_right s.m (show 1≤s.m by unfold Valid at v; omega)
  unfold code
  rw [Nat.sub_mul, Nat.mul_succ]
  simp only [Nat.one_mul,Valid] at *
  omega

private theorem ordered {r δ : Nat} {s t : Cell} (v : Valid r δ s) (w : Valid r δ t)
    (lt : s.m<t.m) : code s<code t := by
  have := (band v).2
  have := (band w).1
  have := Nat.mul_le_mul (show s.m≤t.m-1 by omega) (show s.m+1≤t.m from lt)
  omega

private theorem unique {r δ : Nat} {s t : Cell} (v : Valid r δ s) (w : Valid r δ t)
    (h : code s=code t) : s=t := by
  have e : s.m=t.m := Nat.le_antisymm
    (Nat.le_of_not_gt fun l => by have := ordered w v l; omega)
    (Nat.le_of_not_gt fun l => by have := ordered v w l; omega)
  unfold code at h
  rw [e] at h
  have eq := Nat.add_left_cancel h
  have ek : s.k=t.k := by
    apply Nat.eq_of_mul_eq_mul_left w.1
    have z := v.2.2.2
    rw [e,eq] at z
    exact Nat.add_right_cancel (z.trans w.2.2.2.symm)
  cases s; cases t; simp_all

theorem returnOfCollision {r δ : Nat} (hd : 0<δ) (top : δ≤2*r) {i j : Nat}
    (l : i<j) (h : walk r δ i=walk r δ j) :
    ∃ n, 0<n ∧ n≤j ∧ walk r δ n=walk r δ 0 := by
  induction i generalizing j with
  | zero => exact ⟨j,l,Nat.le_refl _,h.symm⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      obtain ⟨n,a,b,c⟩ := ih (j:=j) (by omega)
        (injective hd top (valid hd top i) (valid hd top j) h)
      exact ⟨n,a,by omega,c⟩

theorem period {r δ : Nat} (hd : 0<δ) (top : δ≤2*r) :
    ∃ n, 0<n ∧ n≤2*r*r+r ∧ walk r δ n=walk r δ 0 := by
  apply Classical.byContradiction
  intro bad
  apply Uniform.pigeon (2*r*r+r) (fun i => code (walk r δ i))
  · intro i _
    have v := valid hd top i
    have := band v
    have h := v.2.2.1
    have a := Nat.mul_le_mul h (show (walk r δ i).m+1≤2*r+1 by omega)
    rw [Nat.mul_succ (2*r), Nat.mul_assoc 2 r (2*r), Nat.mul_comm r (2*r)] at a
    omega
  · intro i j l hj h
    obtain ⟨n,a,b,c⟩ := returnOfCollision hd top l (unique (valid hd top i) (valid hd top j) h)
    exact bad ⟨n,a,Nat.le_trans b hj,c⟩

end DoubleFactorial.Odd.Cycle
