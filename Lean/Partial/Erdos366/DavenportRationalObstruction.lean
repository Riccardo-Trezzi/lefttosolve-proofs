import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Tactic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Algebra.Polynomial.Monic

/-!
The polynomial G and N below are taken from Scott D. Hughes's
Erdos367/Core4027.lean, consulted on 2026-11-28. The argument here is a new
obstruction to using that construction for consecutive 3-full numbers.
It does not prove or disprove Erdos366.erdos_366.variants.weaker.
-/

namespace Erdos366Davenport

def G (t : ℤ) : ℤ :=
  t^9 + 108*t^7 + 216*t^6 + 4374*t^5 + 13608*t^4 +
  99468*t^3 + 215784*t^2 + 998001*t + 1474200

lemma input_multiple_three (t q : ℤ) (h : G t = 1327104*q) :
    t % 3 = 0 := by
  have hm := congrArg (fun z : ℤ => z % 3) h
  norm_num [G, Int.add_emod, Int.mul_emod] at hm
  have hp : Prime (3 : ℤ) := by norm_num
  exact Int.emod_eq_zero_of_dvd (hp.dvd_of_dvd_pow hm)

lemma shifted_polynomial_divisible (s : ℤ) :
    (729 : ℤ) ∣ G (3*s) - 1474200 := by
  refine ⟨27*s^9 + 324*s^7 + 216*s^6 + 1458*s^5 + 1512*s^4 +
    3684*s^3 + 2664*s^2 + 4107*s, ?_⟩
  unfold G
  ring

theorem quotient_mod_nine (t q : ℤ) (h : G t = 1327104*q) :
    q % 9 = 5 := by
  have ht := input_multiple_three t q h
  have heq : t = 3*(t/3) := by omega
  have hd := shifted_polynomial_divisible (t/3)
  rw [← heq, h] at hd
  obtain ⟨w, hw⟩ := hd
  have he : 16384*q - 18200 = 9*w := by linarith
  omega

theorem neighbor_mod_twentyseven (t q : ℤ) (h : G t = 1327104*q) :
    (q^3 + 1) % 27 = 18 := by
  have hm := quotient_mod_nine t q h
  have heq : q = 9*(q/9)+5 := by omega
  have hid : q^3 + 1 =
      27*(27*(q/9)^3 + 45*(q/9)^2 + 25*(q/9) + 4) + 18 := by
    conv_lhs => rw [heq]
    ring
  rw [hid]
  omega

theorem neighbor_not_full (t q : ℤ) (h : G t = 1327104*q) :
    ¬ Nat.Full 3 (q^3 + 1).natAbs := by
  have hm := neighbor_mod_twentyseven t q h
  have hn : q^3 + 1 ≠ 0 := by intro hz; rw [hz] at hm; norm_num at hm
  have hd : (3 : ℤ) ∣ q^3 + 1 := by
    apply Int.dvd_of_emod_eq_zero
    omega
  have hdn : 3 ∣ (q^3 + 1).natAbs := Int.natCast_dvd.mp hd
  have hnabs : (q^3 + 1).natAbs ≠ 0 := by simpa using hn
  intro hf
  have h27 := hf 3 (Nat.mem_primeFactors.mpr ⟨by norm_num, hdn, hnabs⟩)
  norm_num at h27
  have h27z : (27 : ℤ) ∣ q^3 + 1 := Int.natCast_dvd.mpr h27
  have hz := Int.emod_eq_zero_of_dvd h27z
  omega

end Erdos366Davenport

#print axioms Erdos366Davenport.quotient_mod_nine
#print axioms Erdos366Davenport.neighbor_mod_twentyseven
#print axioms Erdos366Davenport.neighbor_not_full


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




namespace Erdos366Davenport

def rationalG (t : ℚ) : ℚ :=
  t^9 + 108*t^7 + 216*t^6 + 4374*t^5 + 13608*t^4 +
  99468*t^3 + 215784*t^2 + 998001*t + 1474200

theorem rational_quotient_obstruction (t : ℚ) (q : ℤ)
    (h : rationalG t = 1327104*(q : ℚ)) :
    ¬ Nat.Full 3 (q^3 + 1).natAbs := by
  obtain ⟨m, _, hm⟩ := RationalMonicParameter.davenport_integer_parameter_and_equation
    t q (by simpa [rationalG] using h)
  exact neighbor_not_full m q (by simpa [G] using hm)

theorem normalized_cube_obstruction (t : ℚ) (n : ℤ)
    (h : (rationalG t / 1327104)^3 = (n : ℚ)) :
    ¬ Nat.Full 3 (n + 1).natAbs := by
  let r : ℚ := rationalG t / 1327104
  have heval : Polynomial.aeval r (Polynomial.X^3 : Polynomial ℤ) = (n : ℚ) := by
    simpa [r] using h
  obtain ⟨q, hq⟩ := RationalMonicParameter.integer_of_monic_integer_value
    (Polynomial.X^3 : Polynomial ℤ) (Polynomial.monic_X_pow 3)
    (by simp) r n heval
  have hG : rationalG t = 1327104*(q : ℚ) := by
    dsimp [r] at hq
    have hx := (div_eq_iff (by norm_num : (1327104 : ℚ) ≠ 0)).mp hq
    simpa [mul_comm] using hx
  have hn : q^3 = n := by
    have hr : r^3 = (n : ℚ) := h
    rw [hq] at hr
    exact_mod_cast hr
  have ho := rational_quotient_obstruction t q hG
  simpa [hn] using ho

end Erdos366Davenport

#print axioms Erdos366Davenport.rational_quotient_obstruction
#print axioms Erdos366Davenport.normalized_cube_obstruction
