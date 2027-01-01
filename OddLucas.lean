import OddRadical

/-! Splitting a Pell power at an odd prime index. -/
namespace DoubleFactorial.Odd.Lucas
open Units Uniform Rank

/-- Replace the second coordinate by 1 without changing the first coordinates. -/
theorem normalize (D u v n : Nat) :
    X D u v n = X (D*(v*v)) u 1 n ∧ Y D u v n = v*Y (D*(v*v)) u 1 n := by
  induction n with
  | zero => simp [X,Y,power]
  | succ n ih =>
    rw [stepX,stepX,stepY D u,stepY (D*(v*v)),ih.1,ih.2]
    constructor <;> grind

private theorem lower {F u : Nat} (hu : 1<u) (k : Nat) :
    2^k≤X F u 1 k ∧ k≤Y F u 1 k := by
  refine ⟨Nat.le_trans (Nat.pow_le_pow_left hu _) (growth _),?_⟩
  induction k with
  | zero => omega
  | succ k ih =>
    rw [stepY,Nat.one_mul]
    have a : 0<X F u 1 k := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega : 0<u)) (growth _)
    have := Nat.le_mul_of_pos_left (Y F u 1 k) (by omega : 0<u)
    omega

/-- The signed factors are the sum and difference of consecutive Lucas terms. -/
theorem splitOdd {F u : Nat} (g : UnitEq F u 1) (hu : 1<u) (k : Nat) :
    ∃ a b, X F u 1 (2*k+1) = (u-1)*(a*a)+1 ∧
      X F u 1 (2*k+1)+1 = (u+1)*(b*b) ∧
      Y F u 1 (2*k+1)=a*b ∧ 2^k+k≤a ∧ 2^k+k≤b := by
  let s := X F u 1 k
  let t := Y F u 1 k
  let v := u-1
  have h : u=v+1 := by omega
  have eq : F=v*v+2*v := by
    unfold UnitEq at g
    rw [h] at g
    grind
  have ns : s*s=F*(t*t)+1 := norm g k
  have sq := congrArg (fun z => v*z) ns
  obtain ⟨l,r⟩ := lower (F:=F) hu k
  have mul : t≤v*t := Nat.le_mul_of_pos_left t (by omega)
  have mul' : t≤(u+1)*t := Nat.le_mul_of_pos_left t (by omega)
  refine ⟨s+(u+1)*t,s+v*t,?_⟩
  rw [stepX F u 1 (2*k),stepY F u 1 (2*k),Nat.two_mul,
    (Units.add F u 1 k k).1,(Units.add F u 1 k k).2]
  change u*(s*s+F*t*t)+F*1*(t*s+s*t) = v*((s+(u+1)*t)*(s+(u+1)*t))+1 ∧
    u*(s*s+F*t*t)+F*1*(t*s+s*t)+1 = (u+1)*((s+v*t)*(s+v*t)) ∧
    1*(s*s+F*t*t)+u*(t*s+s*t) = (s+(u+1)*t)*(s+v*t) ∧
    2^k+k≤s+(u+1)*t ∧ 2^k+k≤s+v*t
  refine ⟨?_,?_,?_,Nat.add_le_add l (Nat.le_trans r mul'),Nat.add_le_add l (Nat.le_trans r mul)⟩
  all_goals rw [h,eq]; rw [eq] at ns sq; grind

private theorem quad (F u k : Nat) :
    ∃ a, 2*X F u 1 (k+2)=2*u^(k+2)+F*((k+2)*(k+1)*u^k+F*a) := by
  induction k with
  | zero => exact ⟨0,by simp [X,power,Nat.pow_two]; grind⟩
  | succ k ih =>
    obtain ⟨a,e⟩ := ih
    obtain ⟨b,h⟩ := (linear F u 1 (k+2)).2
    simp only [Nat.one_mul,Nat.mul_one,show k+2-1=k+1 by omega] at h
    have m := congrArg (fun z => u*z) e
    refine ⟨u*a+2*b,?_⟩
    rw [stepX F u 1 (k+2),h,Nat.pow_succ u (k+2),Nat.pow_succ u k]
    grind

private theorem cubic (F u k : Nat) :
    ∃ a, 6*Y F u 1 (k+3)=6*(k+3)*u^(k+2)+F*((k+3)*(k+2)*(k+1)*u^k+F*a) := by
  induction k with
  | zero => exact ⟨0,by simp [Y,power,Nat.pow_two]; grind⟩
  | succ k ih =>
    obtain ⟨a,e⟩ := ih
    obtain ⟨b,h⟩ := quad F u (k+1)
    have m := congrArg (fun z => u*z) e
    refine ⟨3*b+u*a,?_⟩
    rw [stepY F u 1 (k+3),Nat.one_mul,Nat.mul_add 6,
      show 6*X F u 1 (k+3)=3*(2*X F u 1 (k+3)) from (Nat.mul_assoc 3 2 _),
      Nat.mul_left_comm 6 u,h,e,Nat.pow_succ u (k+2),Nat.pow_succ u k]
    grind

private theorem coBase {p u F : Nat} (hp : PrimeDivisor p) (big : 1<p)
    (g : UnitEq F u 1) (d : p ∣ F) : p.Coprime u := by
  apply (hp.2 u).resolve_left
  intro h
  have z := Nat.dvd_mul_right_of_dvd h u
  simp only [UnitEq,Nat.mul_one] at g
  rw [g] at z
  have := Nat.dvd_one.mp ((Nat.dvd_add_right d).mp z)
  omega

/-- At a ramified prime p ≥ 5 the index-p quotient contains p only once. -/
theorem notSquare {p u F : Nat} (hp : PrimeDivisor p) (big : 5≤p)
    (g : UnitEq F u 1) (d : p ∣ F) : ¬ p*p ∣ Y F u 1 p := by
  have co := coBase hp (by omega) g d
  have c6 : p.Coprime 6 :=
    ((hp.2 2).resolve_left (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega)).mul_right
      ((hp.2 3).resolve_left (fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega))
  intro sq
  obtain ⟨a,e⟩ := cubic F u (p-3)
  rw [show p-3+3=p by omega] at e
  have r := Nat.dvd_mul_left_of_dvd sq 6
  rw [e] at r
  have l : p*p ∣ 6*p*u^(p-3+2) := by
    apply (Nat.dvd_add_left ?_).mp r
    apply Nat.mul_dvd_mul d
    apply Nat.dvd_add _ (Nat.dvd_mul_right_of_dvd d _)
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _) _
  rw [Nat.mul_comm 6,Nat.mul_assoc] at l
  have := (c6.mul_right (co.pow_right _)).eq_one_of_dvd (Nat.dvd_of_mul_dvd_mul_left hp.1 l)
  omega

theorem primeEqual {q p : Nat} (hp : PrimeDivisor p) (big : 1<q) (h : q ∣ p) : q=p := by
  rcases hp.2 q with g|c
  · exact Nat.dvd_antisymm h g
  have := c.symm.eq_one_of_dvd h
  omega

theorem common {p q F u : Nat} (pr : PrimeDivisor p) (qr : PrimeDivisor q)
    (big : 1<q) (g : UnitEq F u 1) (d : q ∣ F) (h : q ∣ Y F u 1 p) : q=p := by
  obtain ⟨s,e⟩ := (linear F u 1 p).2
  simp only [Nat.one_mul,Nat.mul_one] at e
  rw [e] at h
  exact primeEqual pr big (((coBase qr big g d).pow_right _).dvd_of_dvd_mul_right
    ((Nat.dvd_add_left (Nat.dvd_mul_right_of_dvd d s)).mp h))

private theorem bigFactor (k : Nat) (h : 2≤k) : 2*k+1<2^k+k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases l : 2≤k
    · have := ih l
      rw [Nat.pow_succ]
      omega
    rw [show k=1 by omega]
    decide

def Fresh (F z : Nat) := ∃ q, PrimeDivisor q ∧ 1<q ∧ q%2=1 ∧ q ∣ z ∧ ¬q ∣ F

private theorem fresh {p F u z : Nat} (pr : PrimeDivisor p)
    (g : UnitEq F u 1) (d : z ∣ Y F u 1 p) (odd : z%2=1) (pos : 1<z)
    (size : ¬p ∣ z ∨ (5≤p ∧ p<z)) : Fresh F z := by
  apply Classical.byContradiction
  intro no
  have all : ∀ q, 1<q → PrimeDivisor q → q%2=1 → q ∣ z → q=p ∧ q ∣ F := by
    intro q big qr oq hit
    have f : q ∣ F := Classical.byContradiction fun h => no ⟨q,qr,big,oq,hit,h⟩
    exact ⟨common pr qr big g f (Nat.dvd_trans hit d),f⟩
  rcases size with miss|⟨large,lt⟩
  · have bad : z ∣ 1 := by
      apply dividesOfOrders odd
      intro q big qr oq
      have c := (qr.2 z).resolve_left (fun h => miss ((all q big qr oq h).1 ▸ h))
      exact ⟨0,⟨z,by simp,c⟩,by simp⟩
    have := Nat.dvd_one.mp bad
    omega
  · apply Nat.not_le_of_lt lt
    apply Nat.le_of_dvd pr.1
    apply dividesOfOrders odd
    intro q big qr oq
    rcases qr.2 z with ⟨k,e⟩|co
    · obtain ⟨rfl,f⟩ := all q big qr oq ⟨k,e⟩
      have c := (qr.2 k).resolve_left (fun h => notSquare pr large g f
        (Nat.dvd_trans (by rw [e]; exact Nat.mul_dvd_mul (Nat.dvd_refl _) h) d))
      exact ⟨1,⟨k,by rw [Nat.pow_one,e],c⟩,by simp⟩
    exact ⟨0,⟨z,by simp,co⟩,by simp⟩

theorem divMult {F u q i : Nat} (h : q ∣ Y F u 1 i) (n : Nat) :
    q ∣ Y F u 1 (i*n) := by
  rw [(compose ..).2]
  obtain ⟨a,e⟩ := (linear F (X F u 1 i) (Y F u 1 i) n).2
  rw [e]
  exact Nat.dvd_mul_right_of_dvd h _

theorem divGcd {F u q : Nat} (g : UnitEq F u 1) (qr : PrimeDivisor q)
    (big : 1<q) {i j : Nat} (a : q ∣ Y F u 1 i) (b : q ∣ Y F u 1 j) :
    q ∣ Y F u 1 (Nat.gcd i j) := by
  induction i,j using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left]; exact b
  | H1 i j _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ a
    have m := divMult a (j/i)
    have h := norm g (i*(j/i))
    have cp : q.Coprime (X F u 1 (i*(j/i))) := by
      apply (qr.2 _).resolve_left
      intro d
      have s := Nat.dvd_mul_right_of_dvd d (X F u 1 (i*(j/i)))
      rw [h] at s
      have := Nat.dvd_one.mp ((Nat.dvd_add_right
        (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd m _) _)).mp s)
      omega
    have e : q ∣ Y F u 1 (j%i+i*(j/i)) := by rw [Nat.mod_add_div]; exact b
    rw [(Units.add ..).2] at e
    exact cp.dvd_of_dvd_mul_right ((Nat.dvd_add_left (Nat.dvd_mul_left_of_dvd m _)).mp e)

theorem rank {F u q p : Nat} (g : UnitEq F u 1) (qr : PrimeDivisor q)
    (big : 1<q) (pr : PrimeDivisor p) (h : q ∣ Y F u 1 p) (j : Nat) :
    q ∣ Y F u 1 j ↔ p ∣ j := by
  constructor
  · intro l
    have z := divGcd g qr big h l
    rcases pr.2 j with d|co
    · exact d
    rw [show Nat.gcd p j=1 from co] at z
    change q ∣ 1*1+u*0 at z
    simp only [Nat.mul_zero,Nat.add_zero,Nat.one_mul] at z
    have := Nat.dvd_one.mp z
    omega
  · rintro ⟨i,rfl⟩
    exact divMult h i

/-- A new prime with its exact rank and even multiplicity in the pair. -/
def Witness (F u p z w : Nat) : Prop :=
  ∃ q e, PrimeDivisor q ∧ 1<q ∧ q%2=1 ∧ q ∣ z ∧ ¬q ∣ F ∧
    (∀ j, q ∣ Y F u 1 j ↔ p ∣ j) ∧ 0<e ∧ Exact q (2*e) w

theorem ofRank {F u p q z w : Nat} (qr : PrimeDivisor q)
    (hq : 1<q) (oq : q%2=1) (d : q ∣ z) (f : ¬q ∣ F)
    (ranked : ∀ j, q ∣ Y F u 1 j ↔ p ∣ j) (hit : q ∣ Y F u 1 p)
    (pos : 0<w) (eq : w=F*(Y F u 1 p*Y F u 1 p)) : Witness F u p z w := by
  have py : 0<Y F u 1 p := by
    by_cases t : Y F u 1 p=0
    · rw [t,Nat.zero_mul,Nat.mul_zero] at eq; omega
    omega
  obtain ⟨e,h⟩ := exactAt qr hq _ py
  have l := (h.iff hq).mp (show q^1 ∣ Y F u 1 p by rwa [Nat.pow_one])
  have zero : Exact q 0 F := ⟨F,by simp,(qr.2 _).resolve_left f⟩
  refine ⟨q,e,qr,hq,oq,d,f,ranked,l,?_⟩
  rw [eq,← Nat.pow_two,← Nat.zero_add (2*e)]
  exact zero.mul (h.pow 2)

theorem upgrade {F u p z w : Nat} (g : UnitEq F u 1) (pr : PrimeDivisor p)
    (freshZ : Fresh F z) (dv : z ∣ Y F u 1 p) (pos : 0<w)
    (eq : w=F*(Y F u 1 p*Y F u 1 p)) : Witness F u p z w := by
  obtain ⟨q,qr,hq,oq,d,f⟩ := freshZ
  have hit := Nat.dvd_trans d dv
  exact ofRank qr hq oq d f (rank g qr hq pr hit) hit pos eq

theorem oddOfDvd {z a : Nat} (h : z ∣ a) (odd : a%2=1) : z%2=1 := by
  by_cases d : 2 ∣ z
  · have := Nat.dvd_trans d h; omega
  omega

theorem adjacentPrime {F u p a : Nat} (g : UnitEq F u 1) (hu : 1<u)
    (pr : PrimeDivisor p) (big : 1<p) (odd : p%2=1)
    (oa : a%2=1) (x : X F u 1 p=a+1) :
    let w := a*(a+2)
    let l := Witness F u p a w
    let r := Witness F u p (a+2) w
    (l ∨ r) ∧ (5≤p → l ∧ r) := by
  let k := p/2
  have pk : 2*k+1=p := by unfold k; omega
  obtain ⟨s,t,e,f,h,hs,ht⟩ := splitOdd g hu k
  rw [pk,x] at e f
  rw [pk] at h
  have l : s ∣ a := by
    rw [Nat.add_right_cancel e]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  have r : t ∣ a+2 := by
    rw [show a+2=(u+1)*(t*t) from f]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _
  have eq : a*(a+2)=F*(Y F u 1 p*Y F u 1 p) := by
    have := norm g p
    unfold UnitEq at this
    rw [x] at this
    grind
  have pos := Nat.mul_pos (show 0<a by omega) (show 0<a+2 by omega)
  have low : 1<2^k+k := by have := Nat.pow_pos (n:=k) (by decide : 0<2); omega
  have aux : 5≤p → 5≤p ∧ p<s ∧ p<t := by
    intro hp
    have := bigFactor k (by omega)
    omega
  have left : ¬p ∣ s ∨ 5≤p → Witness F u p a (a*(a+2)) := by
    intro good
    have ds : s ∣ Y F u 1 p := by rw [h]; exact Nat.dvd_mul_right _ _
    obtain ⟨q,v,i,j,d,b⟩ := fresh pr g ds (oddOfDvd l oa) (by omega)
      (good.imp_right fun z => ⟨z,(aux z).2.1⟩)
    obtain ⟨p',e',qr,hq,oq,dv,tail⟩ := upgrade g pr ⟨q,v,i,j,d,b⟩ ds pos eq
    exact ⟨p',e',qr,hq,oq,Nat.dvd_trans dv l,tail⟩
  have right : ¬p ∣ t ∨ 5≤p → Witness F u p (a+2) (a*(a+2)) := by
    intro good
    have dt : t ∣ Y F u 1 p := by rw [h]; exact Nat.dvd_mul_left _ _
    have fr := fresh pr g dt (oddOfDvd r (by omega)) (by omega)
      (good.imp_right fun z => ⟨z,(aux z).2.2⟩)
    obtain ⟨q,i,v,hq,oq,d,tail⟩ := upgrade g pr fr dt pos eq
    exact ⟨q,i,v,hq,oq,Nat.dvd_trans d r,tail⟩
  refine ⟨?_,fun z => ⟨left (.inr z),right (.inr z)⟩⟩
  by_cases d : p ∣ s
  · right
    apply right
    left
    intro j
    have w := Nat.dvd_trans d l
    have v := Nat.dvd_trans j r
    have := Nat.le_of_dvd (by decide : 0<2) ((Nat.dvd_add_right w).mp v)
    omega
  exact Or.inl (left (.inl d))

end DoubleFactorial.Odd.Lucas
#print axioms DoubleFactorial.Odd.Lucas.adjacentPrime
