import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

namespace OMA.GapConstruction

lemma power_residue_of_factorial (L q : ℕ) (hq : q.Prime)
    (hq2 : q ≠ 2) (hbound : q ≤ L + 2) :
    Nat.ModEq q (2 ^ ((L + 2).factorial + 1)) 2 := by
  have hcop : Nat.Coprime 2 q :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd
      have he : 2 = q := (Nat.dvd_prime hq).mp hd |>.resolve_left (by decide)
      exact hq2 he.symm))
  have hdiv : q - 1 ∣ (L + 2).factorial :=
    Nat.dvd_factorial (by have := hq.two_le; omega) (by omega)
  obtain ⟨t, ht⟩ := hdiv
  have hf := (Nat.ModEq.pow_card_sub_one_eq_one hq hcop).pow t
  rw [← pow_mul, ← ht, one_pow] at hf
  simpa only [pow_succ, one_mul] using hf.mul_right 2

theorem factorial_gap (L k : ℕ) (hk : k ≤ L) :
    ¬ (2 ^ ((L + 2).factorial + 1) + k).Prime := by
  have hexp : 2 ≤ (L + 2).factorial + 1 := by
    have := Nat.factorial_pos (L + 2)
    omega
  have hpow : 4 ≤ 2 ^ ((L + 2).factorial + 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hexp
  by_cases heven : 2 ∣ k
  · have hdiv : 2 ∣ 2 ^ ((L + 2).factorial + 1) + k := by
      apply dvd_add
      · exact dvd_pow_self 2 (by omega)
      · exact heven
    intro hp
    have h := (Nat.dvd_prime hp).mp hdiv
    rcases h with h | h <;> omega
  · obtain ⟨q, hq, hqdiv⟩ := Nat.exists_prime_and_dvd (by omega : k + 2 ≠ 1)
    have hq2 : q ≠ 2 := by
      intro h
      subst q
      exact heven ((Nat.dvd_add_iff_left (dvd_refl 2)).mpr hqdiv)
    have hqle : q ≤ k + 2 := Nat.le_of_dvd (by omega) hqdiv
    have hm := (power_residue_of_factorial L q hq hq2 (by omega)).add_right k
    have hdiv : q ∣ 2 ^ ((L + 2).factorial + 1) + k := by
      apply Nat.dvd_of_mod_eq_zero
      exact hm.trans (Nat.modEq_zero_iff_dvd.mpr (by simpa [Nat.add_comm] using hqdiv))
    intro hp
    have h := (Nat.dvd_prime hp).mp hdiv
    rcases h with h | h
    · exact hq.ne_one h
    · omega

theorem arbitrarily_long_gaps (L : ℕ) :
    ∃ n : ℕ, 1 < n ∧ ∀ k ≤ L, ¬ (2 ^ n + k).Prime := by
  refine ⟨(L + 2).factorial + 1, ?_, fun k hk => factorial_gap L k hk⟩
  have := Nat.factorial_pos (L + 2)
  omega

end OMA.GapConstruction
