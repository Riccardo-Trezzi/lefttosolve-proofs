import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Lean.Elab.Tactic.Omega

/-!+A necessary condition for transferring a complete divisor cover from a small
exponent residue. The covering primes may be external to 2^(n-1)-1.
Only odd offsets are covered by the predicate below. The divisor 2 is excluded
explicitly and covers the even offsets separately when n is positive.
-/

namespace AdaptiveTransferObstruction

def OddCoverWithPeriod (n L T : ℕ) : Prop :=
  ∀ c : ℕ, 1 ≤ c → c ≤ L → Odd c →
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ orderOf (2 : ZMod q) ∣ T ∧
      q ∣ 2 ^ n + c ∧ q < 2 ^ n + c

theorem forced_prime_order {n r k L T p : ℕ} (hr : 1 ≤ r)
    (hn : n = r + k * T) (hcover : OddCoverWithPeriod n L T)
    (hp : p.Prime) (hlo : 2 ^ r < p) (hhi : p ≤ 2 ^ r + L) :
    orderOf (2 : ZMod p) ∣ T := by
  have hrne : r ≠ 0 := by omega
  have hb : 2 ≤ (2 : ℕ) ^ r := le_self_pow₀ (by decide) hrne
  have hpmod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hbmod : (2 : ℕ) ^ r % 2 = 0 := by simp [Nat.pow_mod, hrne]
  have hcpos : 1 ≤ p - 2 ^ r := by omega
  have hcle : p - 2 ^ r ≤ L := by omega
  have hcodd : Odd (p - 2 ^ r) := by
    rw [Nat.odd_iff]
    omega
  obtain ⟨q, hq, _, hord, hdiv, _⟩ := hcover (p - 2 ^ r) hcpos hcle hcodd
  have hperiod : (2 : ZMod q) ^ T = 1 := orderOf_dvd_iff_pow_eq_one.mp hord
  have hnr : (2 : ZMod q) ^ n = (2 : ZMod q) ^ r := by
    rw [hn, Nat.mul_comm k T, pow_add, pow_mul, hperiod, one_pow, mul_one]
  have hz : ((2 ^ n + (p - 2 ^ r) : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  have heq : 2 ^ r + (p - 2 ^ r) = p := by omega
  have hpzero : (p : ZMod q) = 0 := by
    rw [← heq]
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, hnr] using hz
  have hqdiv : q ∣ p := (ZMod.natCast_eq_zero_iff _ _).mp hpzero
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqdiv
  exact hqp ▸ hord

theorem divisor_period_number {p T : ℕ} (h : orderOf (2 : ZMod p) ∣ T) :
    p ∣ 2 ^ T - 1 := by
  have hperiod : (2 : ZMod p) ^ T = 1 := orderOf_dvd_iff_pow_eq_one.mp h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hpos : 0 < (2 : ℕ) ^ T := pow_pos (by decide) _
  rw [Nat.cast_sub (by omega : 1 ≤ (2 : ℕ) ^ T)]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hperiod, sub_self]

theorem forced_prime_divisor {n r k L T p : ℕ} (hr : 1 ≤ r)
    (hn : n = r + k * T) (hcover : OddCoverWithPeriod n L T)
    (hp : p.Prime) (hlo : 2 ^ r < p) (hhi : p ≤ 2 ^ r + L) :
    p ∣ 2 ^ T - 1 :=
  divisor_period_number (forced_prime_order hr hn hcover hp hlo hhi)

#print axioms forced_prime_order
#print axioms forced_prime_divisor

theorem forced_prime_product {n r k L T : ℕ} (hr : 1 ≤ r)
    (hn : n = r + k * T) (hcover : OddCoverWithPeriod n L T)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 ^ r < p ∧ p ≤ 2 ^ r + L) :
    (∏ p ∈ s, p) ∣ 2 ^ T - 1 := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr hpq)
  · intro p hp
    exact forced_prime_divisor hr hn hcover (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2

theorem forced_prime_count_bound {n r k L T : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T)
    (hn : n = r + k * T) (hcover : OddCoverWithPeriod n L T)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 2 ^ r < p ∧ p ≤ 2 ^ r + L) :
    r * s.card < T := by
  have hdiv := forced_prime_product hr hn hcover s hs
  have hpowT : 2 ≤ (2 : ℕ) ^ T := le_self_pow₀ (by decide) (by omega)
  have hM : 0 < 2 ^ T - 1 := by omega
  have hupp : (∏ p ∈ s, p) ≤ 2 ^ T - 1 := Nat.le_of_dvd hM hdiv
  have hlow : 2 ^ (r * s.card) ≤ ∏ p ∈ s, p := by
    calc
      2 ^ (r * s.card) = ∏ _p ∈ s, (2 ^ r : ℕ) := by simp [pow_mul]
      _ ≤ ∏ p ∈ s, p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p hp => le_of_lt (hs p hp).2.1)
  have hlt : (2 : ℕ) ^ (r * s.card) < 2 ^ T := by omega
  exact (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hlt

#print axioms forced_prime_product
#print axioms forced_prime_count_bound

def intervalPrimes (r L : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ r + L + 1)).filter (fun p => p.Prime ∧ 2 ^ r < p)

theorem interval_prime_count_bound {n r k L T : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T)
    (hn : n = r + k * T) (hcover : OddCoverWithPeriod n L T) :
    r * (intervalPrimes r L).card < T := by
  apply forced_prime_count_bound hr hT hn hcover
  intro p hp
  simp only [intervalPrimes, Finset.mem_filter, Finset.mem_range] at hp
  exact ⟨hp.2.1, hp.2.2, by omega⟩

theorem no_base_prime_of_small_period {n r k L T p : ℕ} (hr : 1 ≤ r) (hT : 1 ≤ T)
    (hn : n = r + k * T) (hcover : OddCoverWithPeriod n L T) (hTr : T ≤ r)
    (hlo : 2 ^ r < p) (hhi : p ≤ 2 ^ r + L) : ¬p.Prime := by
  intro hp
  have hdiv := forced_prime_divisor hr hn hcover hp hlo hhi
  have hpowT : 2 ≤ (2 : ℕ) ^ T := le_self_pow₀ (by decide) (by omega)
  have hpM : p ≤ 2 ^ T - 1 := Nat.le_of_dvd (by omega) hdiv
  have hpowle : (2 : ℕ) ^ T ≤ 2 ^ r := pow_le_pow_right₀ (by decide) hTr
  omega

#print axioms interval_prime_count_bound
#print axioms no_base_prime_of_small_period

end AdaptiveTransferObstruction
