import OddOrders

namespace DoubleFactorial.Odd.Orders

theorem seven : PrimeDivisor 7 := smallOdd (by decide) (by decide) (by decide)

/-- The parity of an exponent determines the power of any square root of unity. -/
theorem parityPow {p m : Nat} (hm : 1 < m) (h : p^2%m=1) (n : Nat) :
    p^n%m = if 2 ∣ n then 1 else p%m := by
  split
  next even => exact multiple hm h even
  next odd =>
    have u := multiple hm h (Nat.dvd_mul_right 2 (n/2))
    conv => lhs; rw [show n = 2*(n/2)+1 by omega,Nat.pow_succ,Nat.mul_mod,u,Nat.one_mul,Nat.mod_mod]

private theorem order20 {u : Nat} (h : 3^u%25=1) : 20 ∣ u := by
  apply exactOrder (by decide : 1<25) (by decide : 0<20) (by decide +kernel) _ h
  intro k d t
  have a := (two.2 k).resolve_left fun e => (by decide : 3^(20/2)%25 ≠ 1) (t 2 e (by decide))
  have b := (five.2 k).resolve_left fun e => (by decide : 3^(20/5)%25 ≠ 1) (t 5 e (by decide))
  have co : k.Coprime 20 := (a.symm.pow_right 2).mul_right b.symm
  exact co.eq_one_of_dvd d

/-- A power of 5 cannot lie two away from a multiple of both 3 and 7. -/
theorem noIsolatedFive {w y : Nat} (d3 : 3 ∣ w) (d7 : 7 ∣ w)
    (diff : 5^y = w+2 ∨ w = 5^y+2) : False := by
  have a := parityPow (by decide : 1<3) (by decide : 5^2%3=1) y
  have b := parityPow (by decide : 1<7) (by decide : (5^3)^2%7=1) y
  rw [Nat.pow_right_comm,Nat.pow_mod] at b
  rcases diff with e|e
  · have r : 5^y%7=2 := by omega
    rw [r] at b
    have even : 2 ∣ y := by
      by_cases he : 2 ∣ y
      · exact he
      rw [ite_eq_right he] at b; contradiction
    rw [ite_eq_left even] at a
    omega
  · have r : 5^y%7=5 := by omega
    have even : 2 ∣ y := by
      by_cases he : 2 ∣ y
      · exact he
      rw [ite_eq_right he] at a; omega
    rw [r,ite_eq_left even] at b
    contradiction

/-- The multiplicity y of 5 dominates the multiplicity z of 7. -/
theorem noIsolatedThree {x y z : Nat} (hz : 1 ≤ z) (yz : z ≤ y)
    (diff : 3^x = 5^y*7^z+2 ∨ 5^y*7^z = 3^x+2) : False := by
  have d5 : 5 ∣ 5^y*7^z := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 5 (by omega : 1 ≤ y)) _
  have d7 : 7 ∣ 5^y*7^z := Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 7 hz) _
  have a := parityPow (by decide : 1<5) (by decide : (3^2)^2%5=1) x
  rw [Nat.pow_right_comm,Nat.pow_mod] at a
  rcases diff with e|e
  · have b := parityPow (by decide : 1<7) (by decide : (3^3)^2%7=1) x
    rw [Nat.pow_right_comm,Nat.pow_mod,show 3^x%7=2 by omega] at b
    rw [show 3^x%5=2 by omega] at a
    by_cases even : 2 ∣ x
    · rw [ite_eq_left even] at a; contradiction
    · rw [ite_eq_right even] at b; contradiction
  have odd : ¬ 2 ∣ x := by
    intro h
    rw [show 3^x%5=3 by omega,ite_eq_left h] at a
    contradiction
  have h4 : 3^x%4=3 := by
    rw [parityPow (by decide) (by decide : 3^2%4=1),ite_eq_right odd]
  have f4 : 5^y%4=1 := multiple (by decide) (by decide : 5^1%4=1) (Nat.one_dvd _)
  have t4 : (5^y*7^z)%4=1 := by omega
  rw [Nat.mul_mod,f4,Nat.one_mul,Nat.mod_mod,
    parityPow (by decide) (by decide : 7^2%4=1)] at t4
  have even : 2 ∣ z := by
    by_cases he : 2 ∣ z
    · exact he
    · rw [ite_eq_right he] at t4; contradiction
  have d25 : 25 ∣ 5^y*7^z := Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 5 (by omega : 2≤y)) _
  have r25 : 3^x%25=23 :=
    (show ∀ a b : Nat, 25 ∣ b → b=a+2 → a%25=23 by intro a b h hb; omega) _ _ d25 e
  have u := order20 (u:=x+7) (by rw [Nat.pow_add,Nat.mul_mod,r25])
  have r11 : 3^x%11=5 := offset (a:=3) (by decide : 1<11) (by decide : 0<20)
    (by decide : 13<20) (by decide) u
  have w : (5^y*7^z)%11=7 := by rw [e,Nat.add_mod,r11]
  have f : (5^y)^5%11=1 := by
    rw [Nat.pow_right_comm,Nat.pow_mod,show 5^5%11=1 by decide,Nat.one_pow]
  have g : (7^z)^5%11=1 := by
    rw [Nat.pow_right_comm]
    exact multiple (by decide) (by decide : (7^5)^2%11=1) even
  have bad : (5^y*7^z)^5%11=1 := by rw [Nat.mul_pow,Nat.mul_mod,f,g]
  rw [Nat.pow_mod,w] at bad
  contradiction

end DoubleFactorial.Odd.Orders
#print axioms DoubleFactorial.Odd.Orders.noIsolatedThree


