import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Tactic

namespace Erdos366PellCubing

def pellY : ℕ → ℕ
  | 0 => 1
  | k + 1 => pellY k * (32 * pellY k ^ 2 + 3)

lemma pellY_five_once (k : ℕ) :
    ∃ z : ℕ, pellY (k+1) = 5*z ∧ ¬ 5 ∣ z := by
  induction k with
  | zero => exact ⟨7, by norm_num [pellY], by norm_num⟩
  | succ k ih =>
    obtain ⟨z, hz, hn⟩ := ih
    refine ⟨z * (800*z^2+3), ?_, ?_⟩
    · change pellY (k+1) * (32 * pellY (k+1)^2 + 3) = _
      rw [hz]
      ring
    · intro hd
      have hp : Nat.Prime 5 := by norm_num
      rcases hp.dvd_mul.mp hd with h | h
      · exact hn h
      · have hmod := Nat.mod_eq_zero_of_dvd h
        norm_num [Nat.add_mod, Nat.mul_mod] at hmod

lemma not_full_of_five_once (z : ℕ) (hn : ¬ 5 ∣ z) :
    ¬ Nat.Full 3 (8 * (5*z)^2) := by
  intro hf
  have hz : z ≠ 0 := by intro h; subst z; simp at hn
  have hnzero : 8*(5*z)^2 ≠ 0 := by positivity
  have hp : Nat.Prime 5 := by norm_num
  have hd : 5 ∣ 8*(5*z)^2 := by use 40*z^2; ring
  have hmem : 5 ∈ (8*(5*z)^2).primeFactors := by
    exact Nat.mem_primeFactors.mpr ⟨hp, hd, hnzero⟩
  have hc := hf 5 hmem
  have he : 8*(5*z)^2 = 25*(8*z^2) := by ring
  rw [he] at hc
  have h125 : 25*5 ∣ 25*(8*z^2) := by norm_num at hc ⊢; exact hc
  have h5 : 5 ∣ 8*z^2 := (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 25)).mp h125
  rcases hp.dvd_mul.mp h5 with h | h
  · norm_num at h
  · exact hn (hp.dvd_of_dvd_pow h)

theorem cubing_never_solves (k : ℕ) :
    ¬ Nat.Full 3 (8 * pellY (k+1)^2) := by
  obtain ⟨z,hz,hn⟩ := pellY_five_once k
  rw [hz]
  exact not_full_of_five_once z hn

theorem no_pair_in_cubing_family (k : ℕ) :
    ¬ (Nat.Full 3 (8 * pellY k^2) ∧ Nat.Full 3 (8 * pellY k^2 + 1)) := by
  cases k with
  | zero => norm_num [pellY, Nat.Full, Nat.primeFactors, Nat.primeFactorsList]
  | succ k => exact fun h ↦ cubing_never_solves k h.1

end Erdos366PellCubing

#print axioms Erdos366PellCubing.cubing_never_solves
#print axioms Erdos366PellCubing.no_pair_in_cubing_family

