import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Tactic

namespace Erdos366SquareClassThree

lemma three_dvd_base_of_full (B : ℕ) (h : Nat.Full 3 (3*B^2)) :
    3 ∣ B := by
  by_cases hB : B = 0
  · simp [hB]
  have hn : 3*B^2 ≠ 0 := by positivity
  have hd : 3 ∣ 3*B^2 := dvd_mul_right _ _
  have hp := h 3 (Nat.mem_primeFactors.mpr ⟨by norm_num, hd, hn⟩)
  have hp' : 3*9 ∣ 3*B^2 := by norm_num at hp ⊢; exact hp
  have h9 : 9 ∣ B^2 := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 3)).mp hp'
  exact Nat.prime_three.dvd_of_dvd_pow (dvd_trans (by norm_num : 3 ∣ 9) h9)

lemma cube_mod_nine (y : ℕ) (hy : y % 3 = 1) : y^3 % 9 = 1 := by
  have hb : y % 9 < 9 := Nat.mod_lt y (by norm_num)
  have hm : y % 9 % 3 = 1 := by omega
  interval_cases hr : y % 9 <;> simp_all [Nat.pow_mod]

theorem core_mod_nine (B c y : ℕ) (hc : c % 3 = 1)
    (he : 3*B^2+1 = c*y^3) (hfull : Nat.Full 3 (3*B^2)) :
    c % 9 = 1 := by
  obtain ⟨k, hk⟩ := three_dvd_base_of_full B hfull
  have h3 := congrArg (fun z : ℕ => z % 3) he
  norm_num [Nat.add_mod, Nat.mul_mod, hc] at h3
  have hy : y % 3 = 1 := by
    have hb : y % 3 < 3 := Nat.mod_lt y (by norm_num)
    have hyc := Nat.pow_mod y 3 3
    interval_cases hr : y % 3
    all_goals norm_num [hr] at hyc
    all_goals omega
  have hy9 := cube_mod_nine y hy
  have h9 := congrArg (fun z : ℕ => z % 9) he
  have hb9 : (3*B^2+1) % 9 = 1 := by
    rw [hk]
    have hi : 3*(3*k)^2+1 = 27*k^2+1 := by ring
    rw [hi]
    omega
  rw [hb9, Nat.mul_mod, hy9] at h9
  simpa using h9.symm

end Erdos366SquareClassThree

#print axioms Erdos366SquareClassThree.core_mod_nine
