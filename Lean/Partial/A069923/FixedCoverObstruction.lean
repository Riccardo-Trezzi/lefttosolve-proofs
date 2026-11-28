import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum

namespace OMA.FixedCoverObstruction

/-- Every sufficiently long consecutive interval contains a number coprime
    to a prescribed positive modulus. This does not assert primality. -/
theorem bounded_coprime_offset (a M : ℕ) (hM : 0 < M) :
    ∃ k : ℕ, 0 < k ∧ k ≤ M + 1 ∧ Nat.Coprime (a + k) M := by
  let k := M - a % M + 1
  have hr : a % M < M := Nat.mod_lt a hM
  have heq : a + k = 1 + M * (a / M + 1) := by
    dsimp [k]
    have hd := Nat.mod_add_div a M
    rw [Nat.mul_add, Nat.mul_one]
    omega
  refine ⟨k, by dsimp [k]; omega, by dsimp [k]; omega, ?_⟩
  rw [heq, Nat.coprime_add_mul_left_left]
  exact Nat.coprime_one_left M

/-- A fixed finite family of divisors cannot cover the entire A069923 interval
    for all large exponents. Take M to be the product of those divisors.
    The survivor supplied here may still be composite with other factors. -/
theorem eventual_uncovered_offset (M n : ℕ) (hM : 0 < M) (hn : M + 2 ≤ n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Nat.nth Nat.Prime (n - 1) ∧
      ∀ q : ℕ, q ∣ M → 1 < q → ¬ q ∣ 2 ^ n + k := by
  obtain ⟨k, hkpos, hkbound, hcop⟩ := bounded_coprime_offset (2 ^ n) M hM
  have hp : n - 1 ≤ Nat.nth Nat.Prime (n - 1) :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le (n - 1)
  refine ⟨k, hkpos, by omega, ?_⟩
  intro q hqM hq hqdiv
  have hdiv := Nat.dvd_gcd hqdiv hqM
  change Nat.gcd (2 ^ n + k) M = 1 at hcop
  rw [hcop] at hdiv
  have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
  omega

end OMA.FixedCoverObstruction

#print axioms OMA.FixedCoverObstruction.bounded_coprime_offset
#print axioms OMA.FixedCoverObstruction.eventual_uncovered_offset
