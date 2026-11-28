import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Tactic

namespace Erdos366ClassDescentLocal

lemma prime_cube_dvd_of_full (n p : ℕ) (hp : p.Prime)
    (hfull : Nat.Full 3 n) (hd : p ∣ n) : p ^ 3 ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  exact hfull p (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)

def admissible (m B q : ℕ) : Prop :=
  ∃ u : Fin m, ∃ a : Fin m,
    let n := (B ^ 3 * (u : ℕ) ^ 2) % m
    (m = 8 → n % 2 = 0 → n = 0) ∧
    (m = 27 → n % 3 = 0 → n = 0) ∧
    (n + 1) % m = (q * (a : ℕ) ^ 3) % m

instance (m B q : ℕ) : Decidable (admissible m B q) := by
  unfold admissible
  infer_instance

theorem necessary_residues (m B q u a : ℕ) (hm : 0 < m)
    (hfull : Nat.Full 3 (B ^ 3 * u ^ 2))
    (he : 1 + B ^ 3 * u ^ 2 = q * a ^ 3) : admissible m B q := by
  refine ⟨⟨u % m, Nat.mod_lt u hm⟩, ⟨a % m, Nat.mod_lt a hm⟩, ?_⟩
  dsimp
  have hn : (B ^ 3 * (u % m) ^ 2) % m = (B ^ 3 * u ^ 2) % m := by
    simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]
  rw [hn]
  refine ⟨?_, ?_, ?_⟩
  · intro hm8 h2
    subst m
    have hd : 2 ∣ B ^ 3 * u ^ 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h8 := prime_cube_dvd_of_full _ 2 (by norm_num) hfull hd
    exact Nat.dvd_iff_mod_eq_zero.mp (by simpa using h8)
  · intro hm27 h3
    subst m
    have hd : 3 ∣ B ^ 3 * u ^ 2 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have h27 := prime_cube_dvd_of_full _ 3 Nat.prime_three hfull hd
    exact Nat.dvd_iff_mod_eq_zero.mp (by simpa using h27)
  · have hemod := congrArg (fun z : ℕ => z % m) he
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, Nat.add_comm]
      using hemod

theorem obstruction_excludes (m B q : ℕ) (hm : 0 < m)
    (h : ¬ admissible m B q) :
    ¬ ∃ u a : ℕ, Nat.Full 3 (B ^ 3 * u ^ 2) ∧
      1 + B ^ 3 * u ^ 2 = q * a ^ 3 := by
  rintro ⟨u, a, hfull, he⟩
  exact h (necessary_residues m B q u a hm hfull he)

theorem admissible_mod_coefficients (m B q : ℕ) :
    admissible m B q ↔ admissible m (B % m) (q % m) := by
  unfold admissible
  simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod]

example : ¬ ∃ u a : ℕ, Nat.Full 3 (4647 ^ 3 * u ^ 2) ∧
    1 + 4647 ^ 3 * u ^ 2 = 16 * a ^ 3 := by
  exact obstruction_excludes 27 4647 16 (by norm_num) (by decide)

end Erdos366ClassDescentLocal

#print axioms Erdos366ClassDescentLocal.necessary_residues
#print axioms Erdos366ClassDescentLocal.obstruction_excludes
