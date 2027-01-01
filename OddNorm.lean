import OddFundamental

/-! Construct auxiliary norm values for every possible square class.
    The construction lifts a root one bit at a time. -/
namespace DoubleFactorial.Odd.Classes

private def Lift (D B a k : Nat) : Prop :=
  ∃ s u : Nat, s%2=1 ∧ s<4*k ∧ B+D*s^2+128=a+8*k*u

private theorem double {D B a k : Nat} (o : D%2=1) (old : Lift D B a k) : Lift D B a (2*k) := by
  obtain ⟨s,u,os,lt,h⟩ := old
  by_cases even : u%2=0
  · refine ⟨s,u/2,os,by omega,?_⟩
    have e : u=2*(u/2) := by omega
    rw [h]
    exact congrArg (a+·) (calc
      8*k*u = 8*k*(2*(u/2)) := congrArg (8*k*·) e
      _ = 8*(2*k)*(u/2) := by ac_rfl)
  let v := u+D*(s+2*k)
  have ev : v=2*(v/2) := by
    have : D*(s+2*k)%2=1 := by rw [Nat.mul_mod,o,show (s+2*k)%2=1 by omega]
    unfold v
    omega
  refine ⟨s+4*k,v/2,by omega,by omega,?_⟩
  calc
    _ = B+D*s^2+128+8*k*(D*(s+2*k)) := by grind
    _ = a+8*k*v := by rw [h,Nat.add_assoc,← Nat.mul_add]
    _ = a+8*k*(2*(v/2)) := congrArg (fun z => a+8*k*z) ev
    _ = _ := by ac_rfl

private theorem coprimeNorm {D s Q t : Nat} (h : 1+D*s^2=Q*t^2) :
    D.Coprime (Q*t) ∧ s.Coprime Q := by
  have a : D.Coprime (1+D*s^2) := by
    unfold Nat.Coprime
    rw [Nat.gcd_add_mul_left_right,Nat.gcd_one_right]
  have b : s.Coprime (1+D*s^2) := by
    unfold Nat.Coprime
    rw [Nat.pow_two,← Nat.mul_assoc,Nat.gcd_add_mul_right_right,Nat.gcd_one_right]
  rw [h,Nat.pow_two,←Nat.mul_assoc] at a b
  exact ⟨a.coprime_dvd_right (Nat.dvd_mul_right _ _),
    b.coprime_dvd_right (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _)⟩

/-- For every D there is a whole progression on which the odd part
    of the norm is 5 mod 8. The square removed is fixed on that progression. -/
theorem normProgression {D : Nat} (md : D%4=3) :
    ∃ s t : Nat, s%2=1 ∧ s<64 ∧ (t=2 ∨ t=4) ∧ ∀ j : Nat,
      ∃ Q : Nat, Q%8=5 ∧ D.Coprime (Q*t) ∧ (s+64*j).Coprime Q ∧
        1^2+D*(s+64*j)^2=Q*t^2 := by
  have o : D%2=1 := by omega
  have ext (s j : Nat) :
      1+D*(s+64*j)^2=1+D*s^2+128*(D*j*(s+32*j)) := by grind
  by_cases first : D%8=3
  · have base : Lift D 1 20 1 :=
      ⟨1,(D+109)/8,rfl,by decide,by rw [Nat.one_pow,Nat.mul_one]; omega⟩
    obtain ⟨s,u,os,lt,h⟩ := double o (double o base)
    refine ⟨s,2,os,by omega,.inl rfl,?_⟩
    intro j
    let Q := (1+D*(s+64*j)^2)/4
    have e : 1+D*(s+64*j)^2=Q*2^2 := by unfold Q; rw [ext]; omega
    exact ⟨Q,by unfold Q; rw [ext]; omega,(coprimeNorm e).1,(coprimeNorm e).2,e⟩
  have base : Lift D 1 80 1 :=
    ⟨1,(D+49)/8,rfl,by decide,by rw [Nat.one_pow,Nat.mul_one]; omega⟩
  obtain ⟨s,u,os,lt,h⟩ := double o (double o (double o (double o base)))
  refine ⟨s,4,os,by omega,.inr rfl,?_⟩
  intro j
  let Q := (1+D*(s+64*j)^2)/16
  have e : 1+D*(s+64*j)^2=Q*4^2 := by unfold Q; rw [ext]; omega
  exact ⟨Q,by unfold Q; rw [ext]; omega,(coprimeNorm e).1,(coprimeNorm e).2,e⟩

theorem adjacentClass {z D y : Nat} (oz : z%2=1) (eq : z*(z+2)=D*(y*y)) :
    D%4=3 := by
  apply Uniform.classMod (x:=z+1) (y:=y) (by omega)
  unfold Units.UnitEq
  rw [← eq]
  grind

private theorem factorNorm {u v s m Q t : Nat} (o : u%2=1) (c : u.Coprime v)
    (small : u*s^2+v≤m*t^2) (ts : t=2 ∨ t=4) (md : Q%8=5)
    (n : (u*s)^2+u*v=Q*t^2) :
    ∃ x B t : Nat, B≤m ∧ B%2=1 ∧ u.Coprime B ∧ (u*B)%8=5 ∧
      (t=2 ∨ t=4) ∧ x^2+u*v=u*B*t^2 := by
  have two := ((Orders.two.2 u).resolve_left (by omega)).symm
  have co : u.Coprime t := by rcases ts with rfl|rfl; exact two; exact two.pow_right 2
  have prod : u*(u*s^2+v)=Q*t^2 := by
    rw [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_two,←Nat.mul_pow,n]
  obtain ⟨B,h⟩ := (co.pow_right 2).dvd_of_dvd_mul_right ⟨_,prod.symm⟩
  rw [h] at prod md n
  rw [Nat.mul_assoc u B] at prod
  have e := Nat.eq_of_mul_eq_mul_left (by omega : 0<u) prod
  have p : B%2=1 := by
    have a : u*B%2=1 := by omega
    rw [Nat.mul_mod,o,Nat.one_mul,Nat.mod_mod] at a
    exact a
  have cop : u.Coprime (B*t^2) := by
    rw [←e,Nat.add_comm]
    unfold Nat.Coprime at *
    rw [Nat.gcd_add_mul_left_right,c]
  have bound : B≤m := Nat.le_of_mul_le_mul_right (by rw [←e]; exact small)
    (Nat.pow_pos (by omega : 0<t))
  exact ⟨u*s,B,t,bound,p,Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right B _) cop,md,ts,n⟩

theorem oddSquareEight {u : Nat} (o : u%2=1) : u*u%8=1 := by
  obtain ⟨j,e⟩ : ∃ j, u=4*j+1 ∨ u=4*j+3 := ⟨u/4,by omega⟩
  rcases e with e|e
  · have h : u*u=8*(2*j*j+j)+1 := by grind
    omega
  have h : u*u=8*(2*j*j+3*j+1)+1 := by grind
  omega

/-- For arbitrary coprime factors u and v, the small auxiliary modulus
    has a prescribed factor u. Its complementary factor is at most m. -/
theorem splitNorm {u v m : Nat} (o : u%2=1) (c : u.Coprime v) (md : (u*v)%4=3)
    (small : if u*v%8=3 then 49*u+v≤4*m else 961*u+v≤16*m) :
    ∃ x B t : Nat, B≤m ∧ B%2=1 ∧ u.Coprime B ∧ (u*B)%8=5 ∧
      (t=2 ∨ t=4) ∧ x^2+u*v=u*B*t^2 := by
  have us := oddSquareEight o
  have o2 : u*u%2=1 := by omega
  by_cases first : u*v%8=3
  · rw [ite_eq_left first] at small
    have base : Lift (u*u) (u*v) 20 1 :=
      ⟨1,(u*v+u*u+108)/8,rfl,by decide,by rw [Nat.one_pow,Nat.mul_one]; omega⟩
    obtain ⟨r,j,od,lt,h⟩ := double o2 (double o2 base)
    obtain ⟨s,b,e⟩ : ∃ s, s≤7 ∧ (s=r ∨ s+r=16) := by
      by_cases l : r≤7
      · exact ⟨r,l,.inl rfl⟩
      exact ⟨16-r,by omega,.inr (by omega)⟩
    have a : ((u*s)^2+u*v)%32=20 := by
      rw [Nat.mul_pow,Nat.pow_two u]
      rcases e with rfl|e
      · omega
      have k : u*u*s^2+32*(u*u*r)=u*u*r^2+256*(u*u) := by grind
      omega
    have bound : u*s^2+v≤m*2^2 := by
      have t := Nat.mul_le_mul_left u (Nat.pow_le_pow_left b 2)
      omega
    exact factorNorm (Q:=((u*s)^2+u*v)/4) o c bound (.inl rfl) (by omega) (by omega)
  rw [ite_eq_right first] at small
  have base : Lift (u*u) (u*v) 80 1 :=
    ⟨1,(u*v+u*u+48)/8,rfl,by decide,by rw [Nat.one_pow,Nat.mul_one]; omega⟩
  obtain ⟨r,j,od,lt,h⟩ := double o2 (double o2 (double o2 (double o2 base)))
  obtain ⟨s,b,e⟩ : ∃ s, s≤31 ∧ (s=r ∨ s+r=64) := by
    by_cases l : r≤31
    · exact ⟨r,l,.inl rfl⟩
    exact ⟨64-r,by omega,.inr (by omega)⟩
  have a : ((u*s)^2+u*v)%128=80 := by
    rw [Nat.mul_pow,Nat.pow_two u]
    rcases e with rfl|e
    · omega
    have k : u*u*s^2+128*(u*u*r)=u*u*r^2+4096*(u*u) := by grind
    omega
  have bound : u*s^2+v≤m*4^2 := by
    have t := Nat.mul_le_mul_left u (Nat.pow_le_pow_left b 2)
    omega
  exact factorNorm (Q:=((u*s)^2+u*v)/16) o c bound (.inr rfl) (by omega) (by omega)

end DoubleFactorial.Odd.Classes
#print axioms DoubleFactorial.Odd.Classes.normProgression
#print axioms DoubleFactorial.Odd.Classes.adjacentClass
#print axioms DoubleFactorial.Odd.Classes.splitNorm
