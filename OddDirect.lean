import OddSlots
import DirectData

namespace DoubleFactorial.Odd

private theorem allBelowSound {f : Nat → Bool} {n : Nat}
    (ok : allBelow f n = true) {i : Nat} (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true] at ok
    by_cases eqn : i = n
    · exact eqn.symm ▸ ok.1
    · exact ih ok.2 (by omega)

theorem screenSound {b z : Nat} {xs : List Nat} (ch : chain b xs) (pz : z%2 = 1)
    (ok : screen (value xs) z = true) : False := by
  simp only [screen, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at ok
  obtain ⟨⟨size,co⟩,miss⟩ := ok
  have hd := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (value xs) ((df z)^8))
  have mul := (forced ch pz co size hd).2
  rw [Nat.mod_eq_zero_of_dvd mul] at miss
  contradiction

private theorem rejectSound {b d c : Nat} {xs : List Nat} (eqn : c = b+2*d)
    (rep : Represents b d xs) (ok : reject c d = true) : False := by
  obtain ⟨_,_,_,_,ch,e⟩ := rep
  simp only [reject, ending, show c-2*d=b by omega, e, Bool.or_eq_true] at ok
  rcases ok with ((((((h|h)|h)|h)|h)|h)|h)|h <;> exact screenSound ch (by decide) h

private theorem modDiff {a b m : Nat} :
    a%m = b%m ↔ (m : Int) ∣ (a : Int) - b := by
  rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
    ← Int.natCast_emod, ← Int.natCast_emod]
  omega

theorem crt {M q n s : Nat} (cop : M.Coprime q)
    (h : n%M = s%M) (g : n%q = s%q) (lt : s < M*q) :
    n % (M*q) = s := by
  have abs {k : Nat} (hk : n%k = s%k) : k ∣ ((n : Int) - s).natAbs :=
    Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr (modDiff.mp hk))
  have t := cop.mul_dvd_of_dvd_of_dvd (abs h) (abs g)
  have hm := modDiff.mpr (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr t))
  exact hm.trans (Nat.mod_eq_of_lt lt)

private theorem visitSound {b d c : Nat} {xs : List Nat} (eqn : c = b+2*d)
    (rep : Represents b d xs) (t : Direct) (length : d = t.d)
    (lo : t.lo ≤ c) (hi : c < t.hi) (steps : List Step)
    (slots : ∀ u ∈ steps, OddGap.Slot c t.d u.1)
    (M r : Nat) (res : c % M = r) (ok : visit t M r steps = true) : False := by
  induction steps generalizing M r with
  | nil =>
    rw [visit] at ok
    have lt : c/M < (t.hi-1)/M+1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
    have h := allBelowSound ok lt
    have e : r + M*(c/M) = c := by rw [← res, Nat.mod_add_div]
    simp only [e, Bool.or_eq_true, Nat.ble_eq] at h
    rcases h with (out|out)|pass
    · omega
    · omega
    · rw [← length] at pass
      exact rejectSound eqn rep pass
  | cons u us ih =>
    obtain ⟨q,a⟩ := u
    obtain ⟨j,hj,hd⟩ := slots (q,a) (by simp)
    have hq : c%q = (2*j)%q := by
      apply modDiff.mpr
      rw [Int.natCast_mul]
      exact hd
    rw [visit, Bool.and_eq_true, Bool.and_eq_true] at ok
    have cop : M.Coprime q := Nat.eq_of_beq_eq_true ok.1.2
    have h := allBelowSound ok.2 hj
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨sq,sm⟩,lt⟩,pass⟩ := h
    have next := crt cop (res.trans sm.symm) (hq.trans sq.symm) lt
    rcases pass with out | rec
    · have := Nat.mod_le c (M*q)
      omega
    · exact ih (fun x hx => slots x (by simp [hx])) _ _ next rec

theorem directSound {b d : Nat} {xs : List Nat} (rep : Represents b d xs)
    {t : Direct} (valid : t.valid = true) (length : d = t.d)
    (lo : t.lo ≤ b+2*d) (hi : b+2*d < t.hi)
    (needs : ∀ u ∈ t.steps, Required (value xs) d u.1) : False := by
  have ⟨hb,pb,hd,_,_,e⟩ := rep
  refine visitSound (b:=b) (d:=d) rfl rep t length lo hi t.steps ?_ 2 1 (by omega) valid
  intro u hu
  exact slot (by omega) (by omega) (e.symm ▸ needs u hu : Required (block b d) d u.1)

end DoubleFactorial.Odd
#print axioms DoubleFactorial.Odd.directSound

