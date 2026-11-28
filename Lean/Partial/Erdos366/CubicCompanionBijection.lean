import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic

namespace Erdos366CubicCompanion

theorem companion_iff (d x y : ℤ) (hd : d ≠ 0) (hs : Squarefree d) :
    x^3 - d*y^3 = d ↔ ∃ z : ℤ, x = d*z ∧ y^3-d^2*z^3 = -1 := by
  constructor
  · intro h
    have hp : d ∣ x^3 := by
      use y^3+1
      linear_combination h
    have hx : d ∣ x := (hs.dvd_pow_iff_dvd (by norm_num : (3 : ℕ) ≠ 0)).mp hp
    obtain ⟨z, hx⟩ := hx
    refine ⟨z, hx, ?_⟩
    rw [hx] at h
    have he : d*(y^3-d^2*z^3+1)=0 := by
      linear_combination -h
    have he' := (mul_eq_zero.mp he).resolve_left hd
    linarith
  · rintro ⟨z, hx, hz⟩
    rw [hx]
    linear_combination -d*hz

theorem companion_quotient (d x y : ℤ) (hd : d ≠ 0) (hs : Squarefree d)
    (h : x^3-d*y^3=d) : d ∣ x ∧ y^3-d^2*(x/d)^3 = -1 := by
  obtain ⟨z, hx, hz⟩ := (companion_iff d x y hd hs).mp h
  constructor
  · exact ⟨z, hx⟩
  · rw [hx]
    simpa [hd] using hz

theorem companion_reverse (d y z : ℤ) (h : y^3-d^2*z^3 = -1) :
    (d*z)^3-d*y^3=d := by
  linear_combination -d*h

end Erdos366CubicCompanion

#print axioms Erdos366CubicCompanion.companion_iff
#print axioms Erdos366CubicCompanion.companion_quotient
#print axioms Erdos366CubicCompanion.companion_reverse
