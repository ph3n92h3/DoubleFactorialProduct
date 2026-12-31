import OddFour

/-! Local obstructions on three consecutive odd integers. -/
namespace DoubleFactorial.Odd.Four
open Orders

def Supported (a : Nat) := ∃ n : Nat, a ∣ (3*5*7*11)^n

theorem supported {a w : Nat} (s : Shape w) (d : a ∣ w) : Supported a := by
  obtain ⟨x,y,z,t,_,_,_,e⟩ := s
  rw [e] at d
  refine ⟨x+y+z+t,Nat.dvd_trans d ?_⟩
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega)))
    (Nat.pow_dvd_pow _ (by omega))) (Nat.pow_dvd_pow _ (by omega))

theorem dropEleven {a : Nat} (s : Supported a) (h : ¬11 ∣ a) :
    ∃ n : Nat, a ∣ 15^n*7^n := by
  obtain ⟨n,d⟩ := s
  rw [Nat.mul_pow,Nat.mul_pow] at d
  exact ⟨n,(((eleven.2 a).resolve_left h).symm.pow_right _).dvd_of_dvd_mul_right d⟩

theorem hits {a : Nat} (ha : 9≤a) (u : Supported a) (v : Supported (a+2))
    (w : Supported (a+4)) : 11 ∣ a ∨ 11 ∣ a+2 ∨ 11 ∣ a+4 := by
  by_cases p : 11 ∣ a
  · exact Or.inl p
  by_cases q : 11 ∣ a+2
  · exact Or.inr (.inl q)
  by_cases r : 11 ∣ a+4
  · exact Or.inr (.inr r)
  obtain ⟨i,di⟩ := dropEleven u p
  obtain ⟨j,dj⟩ := dropEleven v q
  obtain ⟨k,dk⟩ := dropEleven w r
  have d := Nat.mul_dvd_mul dk (Nat.mul_dvd_mul dj di)
  rw [← Nat.mul_pow,← Nat.mul_pow,← Nat.mul_pow,← Nat.pow_add,← Nat.pow_add,Nat.mul_pow] at d
  exact False.elim (noTriple ha d)

/-- The two neighbours of a multiple A of 11 are named by their
    differences modulo 3. The second one is A+2 or A-4. -/
def Window (a b c : Nat) :=
  (b=a+4 ∧ c=a+2) ∨ (a=b+2 ∧ c=a+2) ∨ (a=b+2 ∧ a=c+4)

theorem orient {u : Nat} (h : 9≤u) (s : Supported u) (t : Supported (u+2))
    (v : Supported (u+4)) :
    ∃ a b c, Window a b c ∧ 11 ∣ a ∧
      (∀ P : Nat → Prop, P u ∧ P (u+2) ∧ P (u+4) ↔ P a ∧ P b ∧ P c) := by
  rcases hits h s t v with d|d|d
  · exact ⟨u,u+4,u+2,.inl ⟨rfl,rfl⟩,d,fun _ => by grind⟩
  · exact ⟨u+2,u,u+4,.inr (.inl ⟨rfl,rfl⟩),d,fun _ => Iff.intro
      (fun h => ⟨h.2.1,h.1,h.2.2⟩) (fun h => ⟨h.2.1,h.1,h.2.2⟩)⟩
  · exact ⟨u+4,u+2,u,.inr (.inr ⟨rfl,rfl⟩),d,fun _ => by grind⟩

private theorem fifth {a b : Nat} (d : a ∣ 15^b) : a^5%11=1 := by
  change a ∣ (3*5)^b at d
  rw [Nat.mul_pow] at d
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp d
  obtain ⟨i,rfl⟩ := divisorOfPower three hu
  obtain ⟨j,rfl⟩ := divisorOfPower five hv
  rw [Nat.mul_pow,Nat.pow_right_comm,Nat.pow_right_comm 5,Nat.mul_mod,
    Nat.pow_mod,show 3^5%11=1 by decide,Nat.one_pow,
    Nat.pow_mod (5^5),show 5^5%11=1 by decide,Nat.one_pow]

theorem sevenThird {a b c : Nat} (w : Window a b c) (d : 11 ∣ a)
    (s : Supported c) : 7 ∣ c := by
  unfold Window at w
  have r : c%11=2 ∨ c%11=7 := by omega
  obtain ⟨n,h⟩ := dropEleven s (by omega)
  rcases seven.2 c with f|co
  · exact f
  have e := fifth ((co.symm.pow_right n).dvd_of_dvd_mul_right h)
  rw [Nat.pow_mod] at e
  rcases r with r|r <;> rw [r] at e <;> contradiction

private theorem order {k : Nat} (h : 3^k%11=1) : 5 ∣ k := by
  apply exactOrder (by decide : 1<11) (by decide : 0<5) (by decide : 3^5%11=1) _ h
  intro n d g
  have co := (five.2 n).resolve_left fun h =>
    (by decide : 3^(5/5)%11 ≠ 1) (g 5 h (by decide))
  exact co.symm.eq_one_of_dvd d

theorem noThirdPower {a b c k : Nat} (w : Window a b c)
    (d : 11 ∣ a) (e : 25 ∣ a) (f : b=3^k) : False := by
  subst b
  have h : 3^k=a+4 ∨ a=3^k+2 := by unfold Window at w; omega
  rcases h with h|h
  · have u : 5 ∣ k+1 := order (by rw [Nat.pow_add,Nat.mul_mod,show 3^k%11=4 by omega])
    have g := multiple (by decide : 1<25) (by decide : (3^4)^5%25=1) u
    rw [Nat.pow_right_comm,Nat.pow_mod,Nat.pow_succ 3 k,Nat.mul_mod,show 3^k%25=4 by omega] at g
    contradiction
  · have u : 5 ∣ k+3 := order (by rw [Nat.pow_add,Nat.mul_mod,show 3^k%11=9 by omega])
    have g := multiple (by decide : 1<25) (by decide : (3^4)^5%25=1) u
    rw [Nat.pow_right_comm,Nat.pow_mod,Nat.pow_add,Nat.mul_mod,show 3^k%25=23 by omega] at g
    contradiction

private theorem pureSeven {c : Nat} (s : Supported c)
    (m3 : ¬3 ∣ c) (m5 : ¬5 ∣ c) (m11 : ¬11 ∣ c) : ∃ k : Nat, c=7^k := by
  obtain ⟨n,d⟩ := dropEleven s m11
  have co : c.Coprime 15 := ((three.2 c).resolve_left m3).symm.mul_right
    ((five.2 c).resolve_left m5).symm
  exact divisorOfPower seven ((co.pow_right n).dvd_of_dvd_mul_left d)

private theorem noEleven {a b c k : Nat} (w : Window a b c) (e : a=11^k)
    (d7 : 7 ∣ c) (f : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) : False := by
  have u : a%5=1 := by rw [e,Nat.pow_mod,show 11%5=1 by decide,Nat.one_pow]
  have v : c=a+2 := by unfold Window at w; omega
  have h : a^3%7=1 := by
    rw [e,Nat.pow_right_comm,Nat.pow_mod,show 11^3%7=1 by decide,Nat.one_pow]
  rw [Nat.pow_mod,show a%7=5 by omega] at h
  contradiction

private theorem noThree {a b c : Nat} (w : Window a b c)
    (db : 1<b) (sb : Supported b) (sc : Supported c)
    (d : 11 ∣ a) (d7 : 7 ∣ c) (d3 : 3 ∣ a) : False := by
  unfold Window at w
  obtain ⟨n,h⟩ := dropEleven sb (by omega)
  have p := (((seven.2 b).resolve_left (by omega)).symm.pow_right _).dvd_of_dvd_mul_right h
  have f : 5 ∣ b := (support db p).resolve_left (by omega)
  obtain ⟨k,e⟩ := pureSeven sc (by omega) (by omega) (by omega)
  have u : c%3=1 := by rw [e,Nat.pow_mod,show 7%3=1 by decide,Nat.one_pow]
  omega

/-- A window hitting 5 must carry a square of 7, but its factor of 5 is simple. -/
theorem constraints {a b c : Nat} (w : Window a b c) (d : 11 ∣ a)
    (db : 1<b) (dc : 7<c) (sa : Supported a) (sb : Supported b) (sc : Supported c)
    (f : 5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ c) : 5 ∣ a ∧ ¬25 ∣ a ∧ 49 ∣ c := by
  have d7 := sevenThird w d sc
  have win := w
  unfold Window at win
  have m3 := noThree w db sb sc d d7
  have d5 : 5 ∣ a := by
    rcases five.2 a with f5|c5
    · exact f5
    obtain ⟨n,h⟩ := sa
    rw [Nat.mul_pow] at h
    have co : a.Coprime (3*5*7) := (((three.2 a).resolve_left m3).symm.mul_right
      c5.symm).mul_right ((seven.2 a).resolve_left (by omega)).symm
    obtain ⟨k,e⟩ := divisorOfPower eleven ((co.pow_right n).dvd_of_dvd_mul_left h)
    exact False.elim (noEleven w e d7 f)
  obtain ⟨n,h⟩ := dropEleven sb (by omega)
  have p := (((seven.2 b).resolve_left (by omega)).symm.pow_right _).dvd_of_dvd_mul_right h
  have g : 3 ∣ b := (support db p).resolve_right (by omega)
  obtain ⟨k,e⟩ := pure three five rfl p (by omega)
  obtain ⟨l,rfl⟩ := pureSeven sc (by omega) (by omega) (by omega)
  refine ⟨d5,fun v => noThirdPower w d v e,Nat.pow_dvd_pow 7 (show 2≤l from ?_)⟩
  apply Nat.le_of_not_gt
  intro low
  exact Nat.not_le_of_lt dc (Nat.pow_le_pow_right (by decide) (show l≤1 by omega))

end DoubleFactorial.Odd.Four
