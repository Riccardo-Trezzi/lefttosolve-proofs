import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Tactic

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

namespace Erdos366SwappedMonic

theorem from_signed_norm (s r rho h q X Y : ℕ)
    (hs : 0 < s) (hr : 0 < r) (hX : 0 < X) (hY : 0 < Y)
    (hq : q = h * rho ^ 3) (hqpos : 0 < q) (hfull : Nat.Full 3 q)
    (hxd : (s * r) ^ 2 ∣ X) (hyd : rho ∣ Y)
    (hnorm : X ^ 3 + s * r ^ 2 = (s * r ^ 2) * h * Y ^ 3 ∨
      (s * r ^ 2) * h * Y ^ 3 + s * r ^ 2 = X ^ 3) :
    ∃ n > 0, Nat.Full 3 n ∧ Nat.Full 3 (n + 1) := by
  obtain ⟨w, rfl⟩ := hxd
  obtain ⟨a, rfl⟩ := hyd
  have hw : 0 < w := by
    by_contra hw
    have hw0 : w = 0 := by omega
    simp [hw0] at hX
  have ha : 0 < a := by
    by_contra ha
    have ha0 : a = 0 := by omega
    simp [ha0] at hY
  have hv : 0 < s * r ^ 2 := by positivity
  have hweight : Nat.Full 3 (s ^ 5 * r ^ 4) :=
    Erdos366Witness.full_mul
      (Erdos366Witness.full_pow s 3 5 (by omega))
      (Erdos366Witness.full_pow r 3 4 (by omega))
  rcases hnorm with hn | hn
  · have hm : (s * r ^ 2) * (s ^ 5 * r ^ 4 * w ^ 3 + 1) =
        (s * r ^ 2) * (q * a ^ 3) := by
      calc
        _ = ((s * r) ^ 2 * w) ^ 3 + s * r ^ 2 := by ring
        _ = (s * r ^ 2) * h * (rho * a) ^ 3 := hn
        _ = _ := by rw [hq]; ring
    have hg : q * a ^ 3 = (s ^ 5 * r ^ 4) * w ^ 3 + 1 :=
      (Nat.eq_of_mul_eq_mul_left hv hm).symm
    exact Erdos366Witness.from_weighted_cubes q (s ^ 5 * r ^ 4) a w
      (by positivity) hw hfull hweight hg
  · have hm : (s * r ^ 2) * (q * a ^ 3 + 1) =
        (s * r ^ 2) * (s ^ 5 * r ^ 4 * w ^ 3) := by
      calc
        _ = (s * r ^ 2) * h * (rho * a) ^ 3 + s * r ^ 2 := by rw [hq]; ring
        _ = ((s * r) ^ 2 * w) ^ 3 := hn
        _ = _ := by ring
    have hg : (s ^ 5 * r ^ 4) * w ^ 3 = q * a ^ 3 + 1 :=
      (Nat.eq_of_mul_eq_mul_left hv hm).symm
    exact Erdos366Witness.from_weighted_cubes (s ^ 5 * r ^ 4) q w a
      hqpos ha hweight hfull hg

end Erdos366SwappedMonic

#print axioms Erdos366SwappedMonic.from_signed_norm
