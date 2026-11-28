import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Tactic.Positivity

namespace Erdos366Witness

lemma full_mul {k a b : ℕ} (ha : Nat.Full k a) (hb : Nat.Full k b) :
    Nat.Full k (a*b) := by
  intro p hp
  obtain ⟨hprime, hdvd, hne⟩ := Nat.mem_primeFactors.mp hp
  have ha0 : a ≠ 0 := by intro h; subst a; simp at hne
  have hb0 : b ≠ 0 := by intro h; subst b; simp at hne
  rcases hprime.dvd_mul.mp hdvd with h | h
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨hprime,h,ha0⟩)) b
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨hprime,h,hb0⟩)) a

lemma full_pow (n k r : ℕ) (hkr : k ≤ r) : Nat.Full k (n^r) := by
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact pow_dvd_pow_of_dvd_of_le (hprime.dvd_of_dvd_pow hdvd) hkr

theorem from_weighted_cubes (a b x y : ℕ)
    (hb : 0 < b) (hy : 0 < y)
    (haFull : Nat.Full 3 a) (hbFull : Nat.Full 3 b)
    (hgap : a*x^3 = b*y^3+1) :
    ∃ n > 0, Nat.Full 3 n ∧ Nat.Full 3 (n+1) := by
  refine ⟨b*y^3, by positivity, full_mul hbFull (full_pow y 3 3 le_rfl), ?_⟩
  rw [←hgap]
  exact full_mul haFull (full_pow x 3 3 le_rfl)

end Erdos366Witness

#print axioms Erdos366Witness.from_weighted_cubes
