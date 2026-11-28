import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic

open Polynomial

namespace RationalMonicParameter

theorem integer_of_monic_integer_value (p : Polynomial ℤ) (hp : p.Monic)
    (hdegree : 0 < p.natDegree) (t : ℚ) (z : ℤ)
    (hvalue : aeval t p = (z : ℚ)) : ∃ m : ℤ, t = (m : ℚ) := by
  have hm : (p - C z).Monic := hp.sub_of_left
    (lt_of_le_of_lt degree_C_le (natDegree_pos_iff_degree_pos.mp hdegree))
  have hr : aeval t (p - C z) = 0 := by simp [hvalue]
  obtain ⟨m, hm, _⟩ := exists_integer_of_is_root_of_monic hm hr
  exact ⟨m, hm⟩

#print axioms integer_of_monic_integer_value

end RationalMonicParameter

namespace RationalMonicParameter

noncomputable def G : Polynomial ℤ :=
  X^9 + C 108*X^7 + C 216*X^6 + C 4374*X^5 + C 13608*X^4 +
    C 99468*X^3 + C 215784*X^2 + C 998001*X + C 1474200

theorem G_monic : G.Monic := by
  unfold G
  monicity <;> norm_num

theorem G_natDegree : G.natDegree = 9 := by
  unfold G
  compute_degree <;> norm_num

theorem integer_parameter_of_davenport_integer_quotient (t : ℚ) (q : ℤ)
    (h : t^9 + 108*t^7 + 216*t^6 + 4374*t^5 + 13608*t^4 +
      99468*t^3 + 215784*t^2 + 998001*t + 1474200 = 1327104*(q : ℚ)) :
    ∃ m : ℤ, t = (m : ℚ) := by
  apply integer_of_monic_integer_value G G_monic (by rw [G_natDegree]; norm_num)
    t (1327104*q)
  simp only [G, map_add, map_mul, map_pow, aeval_X, aeval_C]
  norm_num
  exact h

#print axioms integer_parameter_of_davenport_integer_quotient

end RationalMonicParameter


namespace RationalMonicParameter

theorem davenport_integer_parameter_and_equation (t : ℚ) (q : ℤ)
    (h : t^9 + 108*t^7 + 216*t^6 + 4374*t^5 + 13608*t^4 +
      99468*t^3 + 215784*t^2 + 998001*t + 1474200 = 1327104*(q : ℚ)) :
    ∃ m : ℤ, t = (m : ℚ) ∧
      m^9 + 108*m^7 + 216*m^6 + 4374*m^5 + 13608*m^4 +
        99468*m^3 + 215784*m^2 + 998001*m + 1474200 = 1327104*q := by
  obtain ⟨m, hm⟩ := integer_parameter_of_davenport_integer_quotient t q h
  refine ⟨m, hm, ?_⟩
  rw [hm] at h
  exact_mod_cast h

#print axioms davenport_integer_parameter_and_equation

end RationalMonicParameter


