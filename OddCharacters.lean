import OddSeven

/-! Two quadratic character arguments for a pair of odd neighbours. -/
namespace DoubleFactorial.Odd
open Orders

namespace Characters

private theorem sign {p q m : Nat} (a : p%m=q%m) (n : Nat) :
    p^n%m=q^n%m := by
  rw [Nat.pow_mod,a,← Nat.pow_mod]

private theorem trivialPow {p m : Nat} (hm : 1<m) (h : p%m=1) (n : Nat) :
    p^n%m=1 := by
  rw [Nat.pow_mod,h,Nat.one_pow,Nat.mod_eq_of_lt hm]

private theorem nonsquare {a b : Nat} (d : 5 ∣ b) (diff : a=b+2 ∨ b=a+2) :
    a^2%5=4 := by
  rw [Nat.pow_mod]
  rcases diff with e|e
  · rw [show a%5=2 by omega]
  · rw [show a%5=3 by omega]

private theorem incompatible {a b y : Nat} (d3 : 3 ∣ a) (d7 : 7 ∣ a)
    (diff : a=b+2 ∨ b=a+2) (r : b%3 = if 2 ∣ y then 1 else 2)
    (s : b^3%7 = if 2 ∣ y then 1 else 6) : False := by
  rw [Nat.pow_mod] at s
  rcases diff with h|h
  · rw [show b%7=5 by omega] at s
    rw [ite_eq_left (show 2 ∣ y from by split at r <;> omega)] at s
    contradiction
  · rw [show b%7=2 by omega] at s
    rw [ite_eq_right (show ¬ 2 ∣ y from by split at r <;> omega)] at s
    contradiction

theorem noCross {x y z t a b : Nat} (ea : a=3^x*7^z) (eb : b=5^y*11^t)
    (d3 : 3 ∣ a) (d7 : 7 ∣ a) (d5 : 5 ∣ b) (diff : a=b+2 ∨ b=a+2) : False := by
  have r : a^2%5=4 := nonsquare d5 diff
  have g : a^2%5=4^(x+z)%5 := by
    rw [ea,Nat.mul_pow,Nat.pow_right_comm,Nat.pow_right_comm 7,Nat.pow_add,
      Nat.mul_mod,sign (by decide : 3^2%5=4%5),sign (by decide : 7^2%5=4%5),← Nat.mul_mod]
  have m : a%4=3 := by
    rw [ea,Nat.mul_mod,sign (by decide : 7%4=3%4),← Nat.mul_mod,← Nat.pow_add,
      parityPow (by decide) (by decide : 3^2%4=1)]
    rw [parityPow (by decide) (by decide : 4^2%5=1)] at g
    split <;> rename_i h
    · rw [ite_eq_left h] at g; omega
    · rfl
  have n : b%4=1 := by omega
  rw [eb,Nat.mul_mod,trivialPow (by decide) (by decide : 5%4=1),Nat.one_mul,Nat.mod_mod] at n
  have even : 2 ∣ t := by
    rw [parityPow (by decide) (by decide : 11^2%4=1)] at n
    split at n
    · assumption
    contradiction
  apply incompatible (y:=y) d3 d7 diff
  · rw [eb,Nat.mul_mod,multiple (by decide) (by decide : 11^2%3=1) even,Nat.mul_one,
      Nat.mod_mod,parityPow (by decide) (by decide : 5^2%3=1)]
  · rw [eb,Nat.mul_pow,Nat.pow_right_comm,Nat.pow_right_comm 11,Nat.mul_mod,
      trivialPow (by decide) (by decide : 11^3%7=1),Nat.mul_one,Nat.mod_mod,
      parityPow (by decide) (by decide : (5^3)^2%7=1)]

set_option maxHeartbeats 500000 in
theorem oddCross {x y z t a b : Nat} (ea : a=3^x*11^t) (eb : b=5^y*7^z)
    (d3 : 3 ∣ a) (d11 : 11 ∣ a) (d5 : 5 ∣ b) (d7 : 7 ∣ b)
    (diff : a=b+2 ∨ b=a+2) :
    ¬2 ∣ x ∧ ¬2 ∣ y ∧ ¬2 ∣ z ∧ ¬2 ∣ t := by
  have ox : ¬2 ∣ x := by
    intro even
    have r := nonsquare d5 diff
    rw [ea,Nat.mul_pow,Nat.pow_right_comm,Nat.pow_right_comm 11,Nat.mul_mod,
      multiple (by decide) (by decide : (3^2)^2%5=1) even,
      trivialPow (by decide) (by decide : 11^2%5=1)] at r
    contradiction
  have e : b=a+2 := by
    rcases diff with h|h
    · have r : a^3%7=1 := by rw [Nat.pow_mod,show a%7=2 by rw [h,Nat.add_mod,Nat.mod_eq_zero_of_dvd d7]]
      rw [ea,Nat.mul_pow,Nat.pow_right_comm,Nat.pow_right_comm 11,Nat.mul_mod,
        parityPow (by decide) (by decide : (3^3)^2%7=1),ite_eq_right ox,
        trivialPow (by decide) (by decide : 11^3%7=1)] at r
      contradiction
    exact h
  have oy : ¬2 ∣ y := by
    intro even
    have r : b%3=2 := by rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd d3]
    rw [eb,Nat.mul_mod,multiple (by decide) (by decide : 5^2%3=1) even,
      trivialPow (by decide) (by decide : 7%3=1)] at r
    contradiction
  have oz : ¬2 ∣ z := by
    intro even
    have r : b^5%11=10 := by rw [Nat.pow_mod,show b%11=2 by rw [e,Nat.add_mod,Nat.mod_eq_zero_of_dvd d11]]
    rw [eb,Nat.mul_pow,Nat.pow_right_comm,Nat.pow_right_comm 7,Nat.mul_mod,
      trivialPow (by decide) (by decide : 5^5%11=1),
      multiple (by decide) (by decide : (7^5)^2%11=1) even] at r
    contradiction
  refine ⟨ox,oy,oz,?_⟩
  intro even
  have r : b%4=3 := by
    rw [eb,Nat.mul_mod,trivialPow (by decide) (by decide : 5%4=1),
      parityPow (by decide) (by decide : 7^2%4=1),ite_eq_right oz]
  have s : a%4=3 := by
    rw [ea,Nat.mul_mod,parityPow (by decide) (by decide : 3^2%4=1),ite_eq_right ox,
      multiple (by decide) (by decide : 11^2%4=1) even]
  rw [e,Nat.add_mod,s] at r
  contradiction

end Characters
end DoubleFactorial.Odd
