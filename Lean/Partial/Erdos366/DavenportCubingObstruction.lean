import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Tactic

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
