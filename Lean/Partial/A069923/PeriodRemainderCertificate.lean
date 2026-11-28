import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Arithmetic certificates for a period of a composite covering.
The lemmas do not assume primality and do not prove the prime interval conjecture.
-/

namespace PeriodRemainderCertificate

/-- A period and a relation between exponents give an integer remainder divisible by `p`. -/
theorem remainder_divisibility
    (p r c T k δ : ℕ)
    (hp : p = 2 ^ r + c)
    (hperiod : p ∣ 2 ^ T - 1)
    (hrelation : T + δ = k * r) :
    (p : ℤ) ∣ (-(c : ℤ)) ^ k - (2 : ℤ) ^ δ := by
  have hbase : (2 : ZMod p) ^ r = -(c : ZMod p) := by
    apply eq_neg_of_add_eq_zero_left
    have hz : ((2 ^ r + c : ℕ) : ZMod p) = 0 := by
      rw [← hp]
      exact ZMod.natCast_self p
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] using hz
  have hperiodz : (2 : ZMod p) ^ T = 1 := by
    have hz : ((2 ^ T - 1 : ℕ) : ZMod p) = 0 := by
      exact (ZMod.natCast_eq_zero_iff (2 ^ T - 1) p).2 hperiod
    have hle : 1 ≤ (2 : ℕ) ^ T := Nat.one_le_pow T 2 (by decide)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hz
    exact sub_eq_zero.mp hz
  have hcong : (-(c : ZMod p)) ^ k = (2 : ZMod p) ^ δ := by
    calc
      (-(c : ZMod p)) ^ k = ((2 : ZMod p) ^ r) ^ k := by rw [hbase]
      _ = (2 : ZMod p) ^ (r * k) := (pow_mul _ _ _).symm
      _ = (2 : ZMod p) ^ (T + δ) := by rw [Nat.mul_comm r k, ← hrelation]
      _ = (2 : ZMod p) ^ T * (2 : ZMod p) ^ δ := pow_add _ _ _
      _ = (2 : ZMod p) ^ δ := by rw [hperiodz, one_mul]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  push_cast
  exact sub_eq_zero.mpr hcong

/-- A sufficiently small remainder forces the sole arithmetic exception. -/
theorem small_remainder_forces_fermat_exception
    (p r c T k δ : ℕ)
    (hp : p = 2 ^ r + c)
    (hperiod : p ∣ 2 ^ T - 1)
    (hrelation : T + δ = k * r)
    (hc : 0 < c)
    (hcodd : Odd c)
    (hk : 0 < k)
    (hsmall : c ^ k + 2 ^ δ < p) :
    δ = 0 ∧ c = 1 ∧ Even k ∧ T = k * r ∧ p = 2 ^ r + 1 := by
  have hdvd := remainder_divisibility p r c T k δ hp hperiod hrelation
  have habs : Int.natAbs ((-(c : ℤ)) ^ k - (2 : ℤ) ^ δ) <
      Int.natAbs (p : ℤ) := by
    calc
      _ ≤ Int.natAbs ((-(c : ℤ)) ^ k) + Int.natAbs ((2 : ℤ) ^ δ) :=
        Int.natAbs_sub_le _ _
      _ = c ^ k + 2 ^ δ := by simp
      _ < p := hsmall
      _ = Int.natAbs (p : ℤ) := rfl
  have heq : (-(c : ℤ)) ^ k = (2 : ℤ) ^ δ := by
    exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd habs)
  have heven : Even k := by
    by_contra hnot
    have hodd : Odd k := Nat.not_even_iff_odd.mp hnot
    rw [hodd.neg_pow] at heq
    have hcpow : 0 < (c : ℤ) ^ k := pow_pos (by exact_mod_cast hc) _
    have htwopow : 0 < (2 : ℤ) ^ δ := pow_pos (by norm_num) _
    linarith
  rw [heven.neg_pow] at heq
  have hnat : c ^ k = 2 ^ δ := by exact_mod_cast heq
  have hδ : δ = 0 := by
    by_contra hδ
    have heventwo : Even ((2 : ℕ) ^ δ) := even_two.pow_of_ne_zero hδ
    have hoddc : Odd (c ^ k) := hcodd.pow
    rw [hnat] at hoddc
    exact (Nat.not_odd_iff_even.mpr heventwo) hoddc
  have hc_one : c = 1 := by
    have hpowone : c ^ k = 1 := by simpa [hδ] using hnat
    have hle : c ≤ c ^ k := Nat.le_self_pow (Nat.ne_of_gt hk) c
    omega
  refine ⟨hδ, hc_one, heven, ?_, ?_⟩
  · simpa [hδ] using hrelation
  · simpa [hc_one] using hp

/-- The exception occurs for the actual period four modulo five. -/
theorem exception_at_five :
    (0 : ℕ) = 0 ∧ (1 : ℕ) = 1 ∧ Even (2 : ℕ) ∧
      (4 : ℕ) = 2 * 2 ∧ (5 : ℕ) = 2 ^ 2 + 1 := by
  exact small_remainder_forces_fermat_exception 5 2 1 4 2 0
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) odd_one (by norm_num) (by norm_num)

#print axioms remainder_divisibility
#print axioms small_remainder_forces_fermat_exception
#print axioms exception_at_five

end PeriodRemainderCertificate
