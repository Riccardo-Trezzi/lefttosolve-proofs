import Mathlib.Tactic

namespace Erdos366PrimeSupport

theorem necessary_cube_residue (p B q u a : ℕ) (hB : p ∣ B)
    (he : 1 + B ^ 3 * u ^ 2 = q * a ^ 3) :
    (q * a ^ 3) % p = 1 % p := by
  have hn : p ∣ B ^ 3 * u ^ 2 := by
    have hi : B ^ 3 * u ^ 2 = B * (B ^ 2 * u ^ 2) := by ring
    rw [hi]
    exact dvd_mul_of_dvd_left hB (B ^ 2 * u ^ 2)
  have hm := congrArg (fun z : ℕ => z % p) he
  have hz := Nat.dvd_iff_mod_eq_zero.mp hn
  simpa only [Nat.add_mod, hz, Nat.add_zero, Nat.mod_mod] using hm.symm

theorem coefficient_obstruction (p B q : ℕ) (hp : 0 < p) (hB : p ∣ B)
    (h : ∀ a : Fin p, (q * (a : ℕ) ^ 3) % p ≠ 1 % p) :
    ¬ ∃ u a : ℕ, 1 + B ^ 3 * u ^ 2 = q * a ^ 3 := by
  rintro ⟨u, a, he⟩
  apply h ⟨a % p, Nat.mod_lt a hp⟩
  have hm := necessary_cube_residue p B q u a hB he
  simpa only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] using hm

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem B4831_q32 : ¬ ∃ u a : ℕ, 1 + 4831 ^ 3 * u ^ 2 = 32 * a ^ 3 := by
  exact coefficient_obstruction 4831 4831 32 (by norm_num) (dvd_refl _) (by decide)

theorem B4903_q32 : ¬ ∃ u a : ℕ, 1 + 4903 ^ 3 * u ^ 2 = 32 * a ^ 3 := by
  exact coefficient_obstruction 4903 4903 32 (by norm_num) (dvd_refl _) (by decide)

theorem B4999_q32 : ¬ ∃ u a : ℕ, 1 + 4999 ^ 3 * u ^ 2 = 32 * a ^ 3 := by
  exact coefficient_obstruction 4999 4999 32 (by norm_num) (dvd_refl _) (by decide)

end Erdos366PrimeSupport

#print axioms Erdos366PrimeSupport.coefficient_obstruction
#print axioms Erdos366PrimeSupport.B4831_q32
#print axioms Erdos366PrimeSupport.B4903_q32
#print axioms Erdos366PrimeSupport.B4999_q32
