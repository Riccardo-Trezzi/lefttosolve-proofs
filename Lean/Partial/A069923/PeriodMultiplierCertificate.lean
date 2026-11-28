import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

/-!
Divisor certificates for common periods of a composite covering.
The modular argument is adapted from `PeriodRemainderCertificate.remainder_divisibility`
in the separately checked workspace file `PeriodRemainderCertificate.lean`.
These lemmas do not assume or prove the prime interval conjecture.
-/

namespace PeriodMultiplierCertificate

/-- The base need only be divisible by `q`, rather than equal to `q`. -/
theorem remainder_divisibility_of_divisor
    (q n c T k δ : ℕ)
    (hbase_dvd : q ∣ 2 ^ n + c)
    (hperiod : q ∣ 2 ^ T - 1)
    (hrelation : T + δ = k * n) :
    (q : ℤ) ∣ (-(c : ℤ)) ^ k - (2 : ℤ) ^ δ := by
  have hbase : (2 : ZMod q) ^ n = -(c : ZMod q) := by
    apply eq_neg_of_add_eq_zero_left
    have hz : ((2 ^ n + c : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ n + c) q).2 hbase_dvd
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hz
  have hperiodz : (2 : ZMod q) ^ T = 1 := by
    have hz : ((2 ^ T - 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ T - 1) q).2 hperiod
    have hle : 1 ≤ (2 : ℕ) ^ T := Nat.one_le_pow T 2 (by decide)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hcong : (-(c : ZMod q)) ^ k = (2 : ZMod q) ^ δ := by
    calc
      (-(c : ZMod q)) ^ k = ((2 : ZMod q) ^ n) ^ k := by rw [hbase]
      _ = (2 : ZMod q) ^ (n * k) := (pow_mul _ _ _).symm
      _ = (2 : ZMod q) ^ (T + δ) := by rw [Nat.mul_comm n k, ← hrelation]
      _ = (2 : ZMod q) ^ T * (2 : ZMod q) ^ δ := pow_add _ _ _
      _ = (2 : ZMod q) ^ δ := by rw [hperiodz, one_mul]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
  push_cast
  exact sub_eq_zero.mpr hcong

private theorem odd_prime_not_dvd_two
    (q : ℕ) (hq : Nat.Prime q) (hodd : Odd q) : ¬ q ∣ 2 := by
  intro hdvd
  have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ q := hq.two_le
  rcases hodd with ⟨a, ha⟩
  omega

/-- An odd multiple of the exponent cannot be a period for a divisor at offset one. -/
theorem odd_multiplier_excludes_offset_one
    (q n t : ℕ) (hq : Nat.Prime q) (hqodd : Odd q) (htodd : Odd t) :
    ¬ (q ∣ 2 ^ n + 1 ∧ q ∣ 2 ^ (t * n) - 1) := by
  rintro ⟨hbase, hperiod⟩
  have hrem := remainder_divisibility_of_divisor q n 1 (t * n) t 0
    hbase hperiod (by omega)
  have htwo_int : (q : ℤ) ∣ (2 : ℤ) := by
    simpa [htodd.neg_one_pow] using hrem
  have htwo : q ∣ 2 := by exact_mod_cast htwo_int
  exact odd_prime_not_dvd_two q hq hqodd htwo

/-- Twice the exponent cannot be a period for an odd prime divisor at offset three. -/
theorem double_multiplier_excludes_offset_three
    (q n : ℕ) (hq : Nat.Prime q) (hqodd : Odd q) :
    ¬ (q ∣ 2 ^ n + 3 ∧ q ∣ 2 ^ (2 * n) - 1) := by
  rintro ⟨hbase, hperiod⟩
  have hrem := remainder_divisibility_of_divisor q n 3 (2 * n) 2 0
    hbase hperiod (by omega)
  have height_int : (q : ℤ) ∣ (8 : ℤ) := by
    norm_num at hrem
    exact hrem
  have height : q ∣ 8 := by exact_mod_cast height_int
  have htwo : q ∣ 2 := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 by norm_num; exact height)
  exact odd_prime_not_dvd_two q hq hqodd htwo

#print axioms remainder_divisibility_of_divisor
#print axioms odd_multiplier_excludes_offset_one
#print axioms double_multiplier_excludes_offset_three

end PeriodMultiplierCertificate
