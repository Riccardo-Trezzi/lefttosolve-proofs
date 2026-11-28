import FormalConjectures.OEIS.«69923»
import FormalConjectures.OEIS.«69923»
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs

/-!
Performance experiment inspired by the tail recursive modular exponentiation and
Boolean list checks in Ezekia1's public PR 33317, commit
469d12f997743aa401b48cb830d359ff875f27d3. The proofs here are derived using a
ZMod invariant and our existing recursive Lucas certificate data. This file
does not assert the unrestricted A69923 conjecture.
-/

namespace PrimeCertificateTail

def powerAcc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, a, e, m, acc =>
    if e = 0 then acc
    else powerAcc fuel (a * a % m) (e / 2) m
      (if e % 2 = 1 then acc * a % m else acc)

theorem powerAcc_cast (fuel a e m acc : ℕ) (he : e < 2 ^ fuel) :
    (powerAcc fuel a e m acc : ZMod m) =
      (acc : ZMod m) * (a : ZMod m) ^ e := by
  induction fuel generalizing a e acc with
  | zero =>
    have heq : e = 0 := by simpa using he
    subst e
    simp [powerAcc]
  | succ fuel ih =>
    have hsmall : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    rw [powerAcc]
    split_ifs with hz hp
    · subst e
      simp
    · rw [ih _ _ _ hsmall]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      have heq : e = e / 2 * 2 + 1 := by omega
      conv_rhs => rw [heq, pow_add, pow_mul, pow_two, pow_one]
      rw [mul_pow]
      ring
    · rw [ih _ _ _ hsmall]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      have heq : e = e / 2 * 2 := by omega
      conv_rhs => rw [heq, pow_mul, pow_two]
      rw [mul_pow]

def modularPower (fuel a e m : ℕ) : ℕ := powerAcc fuel a e m 1 % m

theorem modularPower_cast (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    (modularPower fuel a e m : ZMod m) = (a : ZMod m) ^ e := by
  simp only [modularPower, ZMod.natCast_mod, powerAcc_cast fuel a e m 1 he,
    Nat.cast_one, one_mul]

def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun f => f.1 ^ f.2).prod

theorem factors_prime_nil : ∀ f ∈ ([] : List (ℕ × ℕ)), f.1.Prime := by
  simp

theorem factors_prime_cons {q e : ℕ} {fs : List (ℕ × ℕ)} (hq : q.Prime)
    (hfs : ∀ f ∈ fs, f.1.Prime) : ∀ f ∈ (q, e) :: fs, f.1.Prime := by
  intro f hf
  rcases List.mem_cons.mp hf with heq | hmem
  · subst f
    exact hq
  · exact hfs f hmem

theorem prime_mem_of_dvd_factorProduct {q : ℕ} (hq : q.Prime)
    (factors : List (ℕ × ℕ))
    (hf : ∀ f ∈ factors, f.1.Prime)
    (hd : q ∣ factorProduct factors) :
    ∃ f ∈ factors, q = f.1 := by
  induction factors with
  | nil =>
    simp only [factorProduct, List.map_nil, List.prod_nil] at hd
    exact (hq.not_dvd_one hd).elim
  | cons f fs ih =>
    simp only [factorProduct, List.map_cons, List.prod_cons] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · refine ⟨f, List.mem_cons_self, ?_⟩
      exact (Nat.prime_dvd_prime_iff_eq hq (hf f List.mem_cons_self)).mp
        (hq.dvd_of_dvd_pow hd)
    · obtain ⟨g, hg, heq⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hd
      exact ⟨g, List.mem_cons_of_mem _ hg, heq⟩

def validate (fuel p a : ℕ) (factors : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && decide (factorProduct factors = p - 1) &&
  decide (p - 1 < 2 ^ fuel) && decide (modularPower fuel a (p - 1) p = 1) &&
  factors.all (fun f => decide (modularPower fuel a ((p - 1) / f.1) p ≠ 1))

theorem prime_of_lucas_certificate_tail (fuel p a : ℕ) (factors : List (ℕ × ℕ))
    (hf : ∀ f ∈ factors, f.1.Prime)
    (h : validate fuel p a factors = true) : p.Prime := by
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hbound⟩, hpow⟩, hsub⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [← modularPower_cast fuel a (p - 1) p hbound, hpow]
    simp
  · intro q hq hdiv
    obtain ⟨f, hmem, heq⟩ := prime_mem_of_dvd_factorProduct hq factors hf
      (hprod.symm ▸ hdiv)
    rw [heq]
    have hsmall : (p - 1) / f.1 < 2 ^ fuel :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hbound
    intro heqpow
    have hv := congrArg ZMod.val heqpow
    rw [← modularPower_cast fuel a ((p - 1) / f.1) p hsmall,
      ZMod.val_natCast, modularPower, Nat.mod_mod,
      ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp] at hv
    exact hsub f hmem hv


end PrimeCertificateTail

namespace PrimeIntervalBridge

theorem lower_bound_of_prime {n q : ℕ} (hn : 0 < n)
    (hq : q.Prime) (hlo : 2 ^ n ≤ q)
    (hhi : q ≤ 2 ^ n + Nat.nth Nat.Prime (n - 1)) :
    1 ≤ OeisA69923.a n := by
  unfold OeisA69923.a
  rw [if_neg (Nat.ne_of_gt hn)]
  exact Finset.one_le_card.mpr ⟨q, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hq⟩⟩

theorem lower_bound_of_prime_offset {n d : ℕ} (hn : 0 < n)
    (hq : (2 ^ n + d).Prime) (hd : d ≤ Nat.nth Nat.Prime (n - 1)) :
    1 ≤ OeisA69923.a n := by
  exact lower_bound_of_prime hn hq (Nat.le_add_right _ _) (Nat.add_le_add_left hd _)

theorem lower_bound_of_prime_offset_count {n d : ℕ} (hn : 0 < n)
    (hq : (2 ^ n + d).Prime) (hd : Nat.count Nat.Prime d ≤ n - 1) :
    1 ≤ OeisA69923.a n := by
  apply lower_bound_of_prime_offset hn hq
  exact (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp hd

theorem zero_of_offsets_composite {n : ℕ} (hn : 0 < n)
    (hc : ∀ d ≤ Nat.nth Nat.Prime (n - 1), ¬ (2 ^ n + d).Prime) :
    OeisA69923.a n = 0 := by
  unfold OeisA69923.a
  rw [if_neg (Nat.ne_of_gt hn)]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hqmem, hprime⟩ := Finset.mem_filter.mp hq
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hqmem
  have hd : q - 2 ^ n ≤ Nat.nth Nat.Prime (n - 1) := by omega
  have heq : 2 ^ n + (q - 2 ^ n) = q := by omega
  exact hc (q - 2 ^ n) hd (heq.symm ▸ hprime)

theorem disproof_of_zero {n : ℕ} (hn : 0 < n) (hz : OeisA69923.a n = 0) :
    ¬ (type_of% @OeisA69923.conjecture) := by
  intro h
  have hp := h n hn
  omega

end PrimeIntervalBridge


namespace PrimeCountSieve

/-- Fixed trial divisors. Survival gives only an upper bound on the prime set. -/
def divisors : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

theorem divisors_two_le : ∀ q ∈ divisors, 2 ≤ q := by decide

def survives (n : ℕ) : Bool :=
  decide (2 ≤ n) && divisors.all (fun q => decide (n = q ∨ n % q ≠ 0))

theorem prime_survives {n : ℕ} (hp : n.Prime) : survives n = true := by
  simp only [survives, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, ?_⟩
  intro q hq
  by_cases h : n = q
  · exact Or.inl h
  · refine Or.inr ?_
    intro hmod
    rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
    · have htwo := divisors_two_le q hq
      omega
    · exact h h2.symm

def count : ℕ → ℕ
  | 0 => 0
  | k + 1 => count k + if survives k then 1 else 0

theorem prime_count_le : ∀ k : ℕ, Nat.count Nat.Prime k ≤ count k := by
  intro k
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [Nat.count_succ, count]
    by_cases hp : k.Prime
    · rw [if_pos hp, if_pos (prime_survives hp)]
      omega
    · rw [if_neg hp]
      split_ifs <;> omega


end PrimeCountSieve

set_option exponentiation.threshold 1024
namespace GeneratedPrimeCertificates

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2 : Nat.Prime 2 := by
  decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3 : Nat.Prime 3 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 2 3 2 [(2, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 PrimeCertificateTail.factors_prime_nil)
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5 : Nat.Prime 5 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 3 5 2 [(2, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 PrimeCertificateTail.factors_prime_nil)
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7 : Nat.Prime 7 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 3 7 3 [(2, 1), (3, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11 : Nat.Prime 11 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 4 11 2 [(2, 1), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13 : Nat.Prime 13 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 4 13 2 [(2, 2), (3, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17 : Nat.Prime 17 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 5 17 3 [(2, 4)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 PrimeCertificateTail.factors_prime_nil)
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19 : Nat.Prime 19 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 5 19 2 [(2, 1), (3, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23 : Nat.Prime 23 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 5 23 5 [(2, 1), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_29 : Nat.Prime 29 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 5 29 2 [(2, 2), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_31 : Nat.Prime 31 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 5 31 3 [(2, 1), (3, 1), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_37 : Nat.Prime 37 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 6 37 2 [(2, 2), (3, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_41 : Nat.Prime 41 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 6 41 6 [(2, 3), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_43 : Nat.Prime 43 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 6 43 3 [(2, 1), (3, 1), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_47 : Nat.Prime 47 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 6 47 5 [(2, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_53 : Nat.Prime 53 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 6 53 2 [(2, 2), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_59 : Nat.Prime 59 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 6 59 2 [(2, 1), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_61 : Nat.Prime 61 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 6 61 2 [(2, 2), (3, 1), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_67 : Nat.Prime 67 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 67 2 [(2, 1), (3, 1), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_71 : Nat.Prime 71 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 71 7 [(2, 1), (5, 1), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_73 : Nat.Prime 73 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 73 5 [(2, 3), (3, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_79 : Nat.Prime 79 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 79 3 [(2, 1), (3, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_83 : Nat.Prime 83 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 83 2 [(2, 1), (41, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_41 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_89 : Nat.Prime 89 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 89 3 [(2, 3), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_97 : Nat.Prime 97 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 97 5 [(2, 5), (3, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_101 : Nat.Prime 101 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 101 2 [(2, 2), (5, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_103 : Nat.Prime 103 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 103 5 [(2, 1), (3, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_107 : Nat.Prime 107 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 107 2 [(2, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_109 : Nat.Prime 109 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 109 6 [(2, 2), (3, 3)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_113 : Nat.Prime 113 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 113 3 [(2, 4), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_127 : Nat.Prime 127 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 7 127 3 [(2, 1), (3, 2), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_131 : Nat.Prime 131 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 131 2 [(2, 1), (5, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_137 : Nat.Prime 137 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 137 3 [(2, 3), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_139 : Nat.Prime 139 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 139 2 [(2, 1), (3, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_149 : Nat.Prime 149 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 149 2 [(2, 2), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_151 : Nat.Prime 151 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 151 6 [(2, 1), (3, 1), (5, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_157 : Nat.Prime 157 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 157 5 [(2, 2), (3, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_163 : Nat.Prime 163 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 163 2 [(2, 1), (3, 4)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_167 : Nat.Prime 167 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 167 5 [(2, 1), (83, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_83 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_173 : Nat.Prime 173 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 173 2 [(2, 2), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_179 : Nat.Prime 179 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 179 2 [(2, 1), (89, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_89 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_181 : Nat.Prime 181 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 181 2 [(2, 2), (3, 2), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_191 : Nat.Prime 191 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 191 19 [(2, 1), (5, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_193 : Nat.Prime 193 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 193 5 [(2, 6), (3, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_197 : Nat.Prime 197 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 197 2 [(2, 2), (7, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_199 : Nat.Prime 199 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 199 3 [(2, 1), (3, 2), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_211 : Nat.Prime 211 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 211 2 [(2, 1), (3, 1), (5, 1), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_223 : Nat.Prime 223 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 223 3 [(2, 1), (3, 1), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_227 : Nat.Prime 227 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 227 2 [(2, 1), (113, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_113 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_229 : Nat.Prime 229 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 229 6 [(2, 2), (3, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_233 : Nat.Prime 233 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 233 3 [(2, 3), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_239 : Nat.Prime 239 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 239 7 [(2, 1), (7, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_241 : Nat.Prime 241 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 241 7 [(2, 4), (3, 1), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_251 : Nat.Prime 251 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 8 251 6 [(2, 1), (5, 3)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_257 : Nat.Prime 257 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 257 3 [(2, 8)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 PrimeCertificateTail.factors_prime_nil)
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_263 : Nat.Prime 263 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 263 5 [(2, 1), (131, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_131 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_271 : Nat.Prime 271 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 271 6 [(2, 1), (3, 3), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_277 : Nat.Prime 277 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 277 5 [(2, 2), (3, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_281 : Nat.Prime 281 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 281 3 [(2, 3), (5, 1), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_283 : Nat.Prime 283 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 283 3 [(2, 1), (3, 1), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_293 : Nat.Prime 293 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 293 2 [(2, 2), (73, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_73 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_307 : Nat.Prime 307 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 307 5 [(2, 1), (3, 2), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_311 : Nat.Prime 311 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 311 17 [(2, 1), (5, 1), (31, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_31 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_313 : Nat.Prime 313 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 313 10 [(2, 3), (3, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_317 : Nat.Prime 317 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 317 2 [(2, 2), (79, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_79 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_331 : Nat.Prime 331 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 331 3 [(2, 1), (3, 1), (5, 1), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_337 : Nat.Prime 337 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 337 10 [(2, 4), (3, 1), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_347 : Nat.Prime 347 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 347 2 [(2, 1), (173, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_173 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_353 : Nat.Prime 353 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 353 3 [(2, 5), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_359 : Nat.Prime 359 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 359 7 [(2, 1), (179, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_179 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_367 : Nat.Prime 367 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 367 6 [(2, 1), (3, 1), (61, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_61 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_373 : Nat.Prime 373 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 373 2 [(2, 2), (3, 1), (31, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_379 : Nat.Prime 379 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 379 2 [(2, 1), (3, 3), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_383 : Nat.Prime 383 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 383 5 [(2, 1), (191, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_191 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_389 : Nat.Prime 389 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 389 2 [(2, 2), (97, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_97 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_397 : Nat.Prime 397 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 397 5 [(2, 2), (3, 2), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_401 : Nat.Prime 401 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 401 3 [(2, 4), (5, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_409 : Nat.Prime 409 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 409 21 [(2, 3), (3, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_419 : Nat.Prime 419 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 419 2 [(2, 1), (11, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_421 : Nat.Prime 421 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 421 2 [(2, 2), (3, 1), (5, 1), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_431 : Nat.Prime 431 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 431 7 [(2, 1), (5, 1), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_439 : Nat.Prime 439 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 439 15 [(2, 1), (3, 1), (73, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_73 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_443 : Nat.Prime 443 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 443 2 [(2, 1), (13, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_449 : Nat.Prime 449 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 449 3 [(2, 6), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_457 : Nat.Prime 457 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 457 13 [(2, 3), (3, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_461 : Nat.Prime 461 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 461 2 [(2, 2), (5, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_467 : Nat.Prime 467 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 467 2 [(2, 1), (233, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_233 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_479 : Nat.Prime 479 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 479 13 [(2, 1), (239, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_239 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_487 : Nat.Prime 487 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 487 3 [(2, 1), (3, 5)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_499 : Nat.Prime 499 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 499 7 [(2, 1), (3, 1), (83, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_83 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_503 : Nat.Prime 503 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 503 5 [(2, 1), (251, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_251 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_509 : Nat.Prime 509 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 9 509 2 [(2, 2), (127, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_127 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_521 : Nat.Prime 521 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 521 3 [(2, 3), (5, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_541 : Nat.Prime 541 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 541 2 [(2, 2), (3, 3), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_557 : Nat.Prime 557 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 557 2 [(2, 2), (139, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_139 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_563 : Nat.Prime 563 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 563 2 [(2, 1), (281, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_281 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_577 : Nat.Prime 577 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 577 5 [(2, 6), (3, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_587 : Nat.Prime 587 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 587 2 [(2, 1), (293, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_293 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_593 : Nat.Prime 593 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 593 3 [(2, 4), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_599 : Nat.Prime 599 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 599 7 [(2, 1), (13, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_601 : Nat.Prime 601 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 601 7 [(2, 3), (3, 1), (5, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_607 : Nat.Prime 607 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 607 3 [(2, 1), (3, 1), (101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_101 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_613 : Nat.Prime 613 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 613 2 [(2, 2), (3, 2), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_617 : Nat.Prime 617 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 617 3 [(2, 3), (7, 1), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_619 : Nat.Prime 619 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 619 2 [(2, 1), (3, 1), (103, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_103 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_631 : Nat.Prime 631 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 631 3 [(2, 1), (3, 2), (5, 1), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_641 : Nat.Prime 641 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 641 3 [(2, 7), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_643 : Nat.Prime 643 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 643 11 [(2, 1), (3, 1), (107, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_107 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_653 : Nat.Prime 653 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 653 2 [(2, 2), (163, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_163 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_659 : Nat.Prime 659 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 659 2 [(2, 1), (7, 1), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_661 : Nat.Prime 661 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 661 2 [(2, 2), (3, 1), (5, 1), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_673 : Nat.Prime 673 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 673 5 [(2, 5), (3, 1), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_677 : Nat.Prime 677 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 677 2 [(2, 2), (13, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_691 : Nat.Prime 691 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 691 3 [(2, 1), (3, 1), (5, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_701 : Nat.Prime 701 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 701 2 [(2, 2), (5, 2), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_709 : Nat.Prime 709 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 709 2 [(2, 2), (3, 1), (59, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_59 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_719 : Nat.Prime 719 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 719 11 [(2, 1), (359, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_359 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_727 : Nat.Prime 727 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 727 5 [(2, 1), (3, 1), (11, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_733 : Nat.Prime 733 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 733 6 [(2, 2), (3, 1), (61, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_61 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_743 : Nat.Prime 743 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 743 5 [(2, 1), (7, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_751 : Nat.Prime 751 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 751 3 [(2, 1), (3, 1), (5, 3)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_757 : Nat.Prime 757 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 757 2 [(2, 2), (3, 3), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_761 : Nat.Prime 761 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 761 6 [(2, 3), (5, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_769 : Nat.Prime 769 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 769 11 [(2, 8), (3, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_773 : Nat.Prime 773 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 773 2 [(2, 2), (193, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_193 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_787 : Nat.Prime 787 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 787 2 [(2, 1), (3, 1), (131, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_131 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_797 : Nat.Prime 797 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 797 2 [(2, 2), (199, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_199 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_809 : Nat.Prime 809 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 809 3 [(2, 3), (101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_101 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_811 : Nat.Prime 811 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 811 3 [(2, 1), (3, 4), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_821 : Nat.Prime 821 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 821 2 [(2, 2), (5, 1), (41, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_41 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_823 : Nat.Prime 823 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 823 3 [(2, 1), (3, 1), (137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_137 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_853 : Nat.Prime 853 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 853 2 [(2, 2), (3, 1), (71, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_71 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_859 : Nat.Prime 859 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 859 2 [(2, 1), (3, 1), (11, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_863 : Nat.Prime 863 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 863 5 [(2, 1), (431, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_431 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_877 : Nat.Prime 877 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 877 2 [(2, 2), (3, 1), (73, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_73 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_887 : Nat.Prime 887 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 887 5 [(2, 1), (443, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_443 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_907 : Nat.Prime 907 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 907 2 [(2, 1), (3, 1), (151, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_151 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_911 : Nat.Prime 911 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 911 17 [(2, 1), (5, 1), (7, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_919 : Nat.Prime 919 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 919 7 [(2, 1), (3, 3), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_937 : Nat.Prime 937 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 937 5 [(2, 3), (3, 2), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_941 : Nat.Prime 941 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 941 2 [(2, 2), (5, 1), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_967 : Nat.Prime 967 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 967 5 [(2, 1), (3, 1), (7, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_971 : Nat.Prime 971 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 971 6 [(2, 1), (5, 1), (97, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_97 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_991 : Nat.Prime 991 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 991 6 [(2, 1), (3, 2), (5, 1), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_997 : Nat.Prime 997 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 997 7 [(2, 2), (3, 1), (83, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_83 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1013 : Nat.Prime 1013 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 1013 3 [(2, 2), (11, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1021 : Nat.Prime 1021 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 10 1021 10 [(2, 2), (3, 1), (5, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1031 : Nat.Prime 1031 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1031 14 [(2, 1), (5, 1), (103, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_103 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1033 : Nat.Prime 1033 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1033 5 [(2, 3), (3, 1), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1039 : Nat.Prime 1039 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1039 3 [(2, 1), (3, 1), (173, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_173 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1051 : Nat.Prime 1051 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1051 7 [(2, 1), (3, 1), (5, 2), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1061 : Nat.Prime 1061 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1061 2 [(2, 2), (5, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1063 : Nat.Prime 1063 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1063 3 [(2, 1), (3, 2), (59, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_59 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1069 : Nat.Prime 1069 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1069 6 [(2, 2), (3, 1), (89, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_89 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1087 : Nat.Prime 1087 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1087 3 [(2, 1), (3, 1), (181, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_181 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1091 : Nat.Prime 1091 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1091 2 [(2, 1), (5, 1), (109, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_109 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1093 : Nat.Prime 1093 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1093 5 [(2, 2), (3, 1), (7, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1097 : Nat.Prime 1097 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1097 3 [(2, 3), (137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_137 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1103 : Nat.Prime 1103 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1103 5 [(2, 1), (19, 1), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1109 : Nat.Prime 1109 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1109 2 [(2, 2), (277, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_277 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1117 : Nat.Prime 1117 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1117 2 [(2, 2), (3, 2), (31, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1123 : Nat.Prime 1123 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1123 2 [(2, 1), (3, 1), (11, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1129 : Nat.Prime 1129 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1129 11 [(2, 3), (3, 1), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1151 : Nat.Prime 1151 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1151 17 [(2, 1), (5, 2), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1153 : Nat.Prime 1153 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1153 5 [(2, 7), (3, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1171 : Nat.Prime 1171 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1171 2 [(2, 1), (3, 2), (5, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1187 : Nat.Prime 1187 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1187 2 [(2, 1), (593, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_593 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1213 : Nat.Prime 1213 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1213 2 [(2, 2), (3, 1), (101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_101 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1223 : Nat.Prime 1223 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1223 5 [(2, 1), (13, 1), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1231 : Nat.Prime 1231 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1231 3 [(2, 1), (3, 1), (5, 1), (41, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_41 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1237 : Nat.Prime 1237 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1237 2 [(2, 2), (3, 1), (103, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_103 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1259 : Nat.Prime 1259 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1259 2 [(2, 1), (17, 1), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1277 : Nat.Prime 1277 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1277 2 [(2, 2), (11, 1), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1289 : Nat.Prime 1289 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1289 6 [(2, 3), (7, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1297 : Nat.Prime 1297 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1297 10 [(2, 4), (3, 4)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1319 : Nat.Prime 1319 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1319 13 [(2, 1), (659, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_659 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1327 : Nat.Prime 1327 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1327 3 [(2, 1), (3, 1), (13, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1361 : Nat.Prime 1361 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1361 3 [(2, 4), (5, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1373 : Nat.Prime 1373 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1373 2 [(2, 2), (7, 3)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1381 : Nat.Prime 1381 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1381 2 [(2, 2), (3, 1), (5, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1427 : Nat.Prime 1427 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1427 2 [(2, 1), (23, 1), (31, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_31 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1433 : Nat.Prime 1433 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1433 3 [(2, 3), (179, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_179 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1451 : Nat.Prime 1451 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1451 2 [(2, 1), (5, 2), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1453 : Nat.Prime 1453 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1453 2 [(2, 2), (3, 1), (11, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1459 : Nat.Prime 1459 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1459 3 [(2, 1), (3, 6)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1471 : Nat.Prime 1471 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1471 6 [(2, 1), (3, 1), (5, 1), (7, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1481 : Nat.Prime 1481 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1481 3 [(2, 3), (5, 1), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1483 : Nat.Prime 1483 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1483 2 [(2, 1), (3, 1), (13, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1493 : Nat.Prime 1493 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1493 2 [(2, 2), (373, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_373 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1499 : Nat.Prime 1499 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1499 2 [(2, 1), (7, 1), (107, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_107 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1523 : Nat.Prime 1523 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1523 2 [(2, 1), (761, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_761 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1543 : Nat.Prime 1543 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1543 5 [(2, 1), (3, 1), (257, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_257 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1553 : Nat.Prime 1553 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1553 3 [(2, 4), (97, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_97 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1559 : Nat.Prime 1559 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1559 19 [(2, 1), (19, 1), (41, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_41 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1571 : Nat.Prime 1571 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1571 2 [(2, 1), (5, 1), (157, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_157 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1609 : Nat.Prime 1609 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1609 7 [(2, 3), (3, 1), (67, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_67 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1619 : Nat.Prime 1619 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1619 2 [(2, 1), (809, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_809 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1621 : Nat.Prime 1621 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1621 2 [(2, 2), (3, 4), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1657 : Nat.Prime 1657 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1657 11 [(2, 3), (3, 2), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1663 : Nat.Prime 1663 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1663 3 [(2, 1), (3, 1), (277, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_277 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1669 : Nat.Prime 1669 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1669 2 [(2, 2), (3, 1), (139, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_139 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1699 : Nat.Prime 1699 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1699 3 [(2, 1), (3, 1), (283, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_283 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1721 : Nat.Prime 1721 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1721 3 [(2, 3), (5, 1), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1723 : Nat.Prime 1723 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1723 3 [(2, 1), (3, 1), (7, 1), (41, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_41 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1747 : Nat.Prime 1747 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1747 2 [(2, 1), (3, 2), (97, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_97 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1753 : Nat.Prime 1753 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1753 7 [(2, 3), (3, 1), (73, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_73 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1759 : Nat.Prime 1759 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1759 6 [(2, 1), (3, 1), (293, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_293 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1777 : Nat.Prime 1777 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1777 5 [(2, 4), (3, 1), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1811 : Nat.Prime 1811 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1811 6 [(2, 1), (5, 1), (181, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_181 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1831 : Nat.Prime 1831 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1831 3 [(2, 1), (3, 1), (5, 1), (61, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_61 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1867 : Nat.Prime 1867 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1867 2 [(2, 1), (3, 1), (311, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_311 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1871 : Nat.Prime 1871 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1871 14 [(2, 1), (5, 1), (11, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1889 : Nat.Prime 1889 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1889 3 [(2, 5), (59, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_59 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1901 : Nat.Prime 1901 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1901 2 [(2, 2), (5, 2), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1931 : Nat.Prime 1931 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1931 2 [(2, 1), (5, 1), (193, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_193 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1949 : Nat.Prime 1949 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1949 2 [(2, 2), (487, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_487 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1973 : Nat.Prime 1973 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1973 2 [(2, 2), (17, 1), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1979 : Nat.Prime 1979 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1979 2 [(2, 1), (23, 1), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1993 : Nat.Prime 1993 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 1993 5 [(2, 3), (3, 1), (83, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_83 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2003 : Nat.Prime 2003 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 2003 5 [(2, 1), (7, 1), (11, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2011 : Nat.Prime 2011 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 2011 3 [(2, 1), (3, 1), (5, 1), (67, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_67 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2017 : Nat.Prime 2017 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 2017 5 [(2, 5), (3, 2), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2027 : Nat.Prime 2027 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 11 2027 2 [(2, 1), (1013, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1013 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2053 : Nat.Prime 2053 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2053 2 [(2, 2), (3, 3), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2063 : Nat.Prime 2063 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2063 5 [(2, 1), (1031, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1031 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2069 : Nat.Prime 2069 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2069 2 [(2, 2), (11, 1), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2083 : Nat.Prime 2083 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2083 2 [(2, 1), (3, 1), (347, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_347 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2087 : Nat.Prime 2087 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2087 5 [(2, 1), (7, 1), (149, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_149 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2111 : Nat.Prime 2111 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2111 7 [(2, 1), (5, 1), (211, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_211 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2129 : Nat.Prime 2129 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2129 3 [(2, 4), (7, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2131 : Nat.Prime 2131 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2131 2 [(2, 1), (3, 1), (5, 1), (71, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_71 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2137 : Nat.Prime 2137 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2137 10 [(2, 3), (3, 1), (89, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_89 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2141 : Nat.Prime 2141 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2141 2 [(2, 2), (5, 1), (107, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_107 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2143 : Nat.Prime 2143 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2143 3 [(2, 1), (3, 2), (7, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2161 : Nat.Prime 2161 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2161 23 [(2, 4), (3, 3), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2179 : Nat.Prime 2179 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2179 7 [(2, 1), (3, 2), (11, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2239 : Nat.Prime 2239 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2239 3 [(2, 1), (3, 1), (373, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_373 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2243 : Nat.Prime 2243 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2243 2 [(2, 1), (19, 1), (59, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_59 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2267 : Nat.Prime 2267 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2267 2 [(2, 1), (11, 1), (103, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_103 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2309 : Nat.Prime 2309 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2309 2 [(2, 2), (577, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_577 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2311 : Nat.Prime 2311 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2311 3 [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2333 : Nat.Prime 2333 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2333 2 [(2, 2), (11, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2339 : Nat.Prime 2339 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2339 2 [(2, 1), (7, 1), (167, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_167 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2347 : Nat.Prime 2347 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2347 3 [(2, 1), (3, 1), (17, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2357 : Nat.Prime 2357 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2357 2 [(2, 2), (19, 1), (31, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_31 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2447 : Nat.Prime 2447 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2447 5 [(2, 1), (1223, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1223 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2467 : Nat.Prime 2467 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2467 2 [(2, 1), (3, 2), (137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_137 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2473 : Nat.Prime 2473 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2473 5 [(2, 3), (3, 1), (103, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_103 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2539 : Nat.Prime 2539 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2539 2 [(2, 1), (3, 3), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2543 : Nat.Prime 2543 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2543 5 [(2, 1), (31, 1), (41, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_41 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2579 : Nat.Prime 2579 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2579 2 [(2, 1), (1289, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1289 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2677 : Nat.Prime 2677 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2677 2 [(2, 2), (3, 1), (223, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_223 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2683 : Nat.Prime 2683 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2683 2 [(2, 1), (3, 2), (149, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_149 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2689 : Nat.Prime 2689 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2689 19 [(2, 7), (3, 1), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2741 : Nat.Prime 2741 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2741 2 [(2, 2), (5, 1), (137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_137 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2777 : Nat.Prime 2777 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2777 3 [(2, 3), (347, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_347 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2789 : Nat.Prime 2789 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2789 2 [(2, 2), (17, 1), (41, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_41 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2887 : Nat.Prime 2887 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2887 5 [(2, 1), (3, 1), (13, 1), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2963 : Nat.Prime 2963 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2963 2 [(2, 1), (1481, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1481 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2969 : Nat.Prime 2969 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 2969 3 [(2, 3), (7, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3083 : Nat.Prime 3083 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3083 2 [(2, 1), (23, 1), (67, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_67 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3119 : Nat.Prime 3119 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3119 7 [(2, 1), (1559, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1559 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3181 : Nat.Prime 3181 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3181 7 [(2, 2), (3, 1), (5, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3191 : Nat.Prime 3191 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3191 11 [(2, 1), (5, 1), (11, 1), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3217 : Nat.Prime 3217 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3217 5 [(2, 4), (3, 1), (67, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_67 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3253 : Nat.Prime 3253 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3253 2 [(2, 2), (3, 1), (271, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_271 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3259 : Nat.Prime 3259 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3259 3 [(2, 1), (3, 2), (181, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_181 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3301 : Nat.Prime 3301 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3301 6 [(2, 2), (3, 1), (5, 2), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3361 : Nat.Prime 3361 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3361 22 [(2, 5), (3, 1), (5, 1), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3391 : Nat.Prime 3391 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3391 3 [(2, 1), (3, 1), (5, 1), (113, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_113 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3433 : Nat.Prime 3433 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3433 5 [(2, 3), (3, 1), (11, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3511 : Nat.Prime 3511 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3511 7 [(2, 1), (3, 3), (5, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3527 : Nat.Prime 3527 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3527 5 [(2, 1), (41, 1), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3529 : Nat.Prime 3529 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3529 17 [(2, 3), (3, 2), (7, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3583 : Nat.Prime 3583 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3583 3 [(2, 1), (3, 2), (199, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_199 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3593 : Nat.Prime 3593 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3593 3 [(2, 3), (449, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_449 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3671 : Nat.Prime 3671 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3671 13 [(2, 1), (5, 1), (367, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_367 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3677 : Nat.Prime 3677 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3677 2 [(2, 2), (919, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_919 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3779 : Nat.Prime 3779 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3779 2 [(2, 1), (1889, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1889 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3823 : Nat.Prime 3823 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3823 3 [(2, 1), (3, 1), (7, 2), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3847 : Nat.Prime 3847 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3847 5 [(2, 1), (3, 1), (641, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_641 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3853 : Nat.Prime 3853 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3853 2 [(2, 2), (3, 2), (107, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_107 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3863 : Nat.Prime 3863 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3863 5 [(2, 1), (1931, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1931 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3943 : Nat.Prime 3943 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 3943 3 [(2, 1), (3, 3), (73, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_73 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4013 : Nat.Prime 4013 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 4013 2 [(2, 2), (17, 1), (59, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_59 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4021 : Nat.Prime 4021 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 4021 2 [(2, 2), (3, 1), (5, 1), (67, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_67 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4027 : Nat.Prime 4027 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 4027 3 [(2, 1), (3, 1), (11, 1), (61, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_61 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4051 : Nat.Prime 4051 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 12 4051 10 [(2, 1), (3, 4), (5, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4111 : Nat.Prime 4111 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4111 12 [(2, 1), (3, 1), (5, 1), (137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_137 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4127 : Nat.Prime 4127 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4127 5 [(2, 1), (2063, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_2063 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4157 : Nat.Prime 4157 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4157 2 [(2, 2), (1039, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1039 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4241 : Nat.Prime 4241 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4241 3 [(2, 4), (5, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4243 : Nat.Prime 4243 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4243 2 [(2, 1), (3, 1), (7, 1), (101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_101 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4253 : Nat.Prime 4253 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4253 2 [(2, 2), (1063, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1063 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4261 : Nat.Prime 4261 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4261 2 [(2, 2), (3, 1), (5, 1), (71, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_71 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4339 : Nat.Prime 4339 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4339 10 [(2, 1), (3, 2), (241, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_241 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4349 : Nat.Prime 4349 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4349 2 [(2, 2), (1087, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1087 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4447 : Nat.Prime 4447 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4447 3 [(2, 1), (3, 2), (13, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4523 : Nat.Prime 4523 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4523 5 [(2, 1), (7, 1), (17, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4549 : Nat.Prime 4549 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4549 6 [(2, 2), (3, 1), (379, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_379 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4603 : Nat.Prime 4603 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4603 2 [(2, 1), (3, 1), (13, 1), (59, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_59 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4639 : Nat.Prime 4639 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4639 3 [(2, 1), (3, 1), (773, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_773 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4651 : Nat.Prime 4651 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4651 3 [(2, 1), (3, 1), (5, 2), (31, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_31 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4679 : Nat.Prime 4679 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4679 11 [(2, 1), (2339, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_2339 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4729 : Nat.Prime 4729 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4729 17 [(2, 3), (3, 1), (197, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_197 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4759 : Nat.Prime 4759 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4759 3 [(2, 1), (3, 1), (13, 1), (61, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_61 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4783 : Nat.Prime 4783 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4783 6 [(2, 1), (3, 1), (797, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_797 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4793 : Nat.Prime 4793 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4793 3 [(2, 3), (599, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_599 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4889 : Nat.Prime 4889 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4889 3 [(2, 3), (13, 1), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4943 : Nat.Prime 4943 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4943 7 [(2, 1), (7, 1), (353, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_353 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4969 : Nat.Prime 4969 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 4969 11 [(2, 3), (3, 3), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5003 : Nat.Prime 5003 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5003 2 [(2, 1), (41, 1), (61, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_61 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5087 : Nat.Prime 5087 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5087 5 [(2, 1), (2543, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_2543 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5107 : Nat.Prime 5107 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5107 2 [(2, 1), (3, 1), (23, 1), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5167 : Nat.Prime 5167 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5167 6 [(2, 1), (3, 2), (7, 1), (41, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_41 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5279 : Nat.Prime 5279 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5279 7 [(2, 1), (7, 1), (13, 1), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5347 : Nat.Prime 5347 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5347 3 [(2, 1), (3, 5), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5443 : Nat.Prime 5443 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5443 2 [(2, 1), (3, 1), (907, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_907 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5581 : Nat.Prime 5581 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5581 6 [(2, 2), (3, 2), (5, 1), (31, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_31 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5623 : Nat.Prime 5623 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5623 5 [(2, 1), (3, 1), (937, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_937 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5689 : Nat.Prime 5689 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5689 11 [(2, 3), (3, 2), (79, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_79 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5701 : Nat.Prime 5701 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5701 2 [(2, 2), (3, 1), (5, 2), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5779 : Nat.Prime 5779 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5779 2 [(2, 1), (3, 3), (107, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_107 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5849 : Nat.Prime 5849 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5849 3 [(2, 3), (17, 1), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5923 : Nat.Prime 5923 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5923 2 [(2, 1), (3, 2), (7, 1), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5927 : Nat.Prime 5927 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5927 5 [(2, 1), (2963, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_2963 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5939 : Nat.Prime 5939 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 5939 2 [(2, 1), (2969, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_2969 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6079 : Nat.Prime 6079 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6079 17 [(2, 1), (3, 1), (1013, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1013 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6101 : Nat.Prime 6101 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6101 2 [(2, 2), (5, 2), (61, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_61 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6247 : Nat.Prime 6247 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6247 5 [(2, 1), (3, 2), (347, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_347 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6271 : Nat.Prime 6271 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6271 11 [(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6323 : Nat.Prime 6323 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6323 2 [(2, 1), (29, 1), (109, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_109 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6451 : Nat.Prime 6451 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6451 3 [(2, 1), (3, 1), (5, 2), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6481 : Nat.Prime 6481 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6481 7 [(2, 4), (3, 4), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6569 : Nat.Prime 6569 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6569 3 [(2, 3), (821, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_821 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6619 : Nat.Prime 6619 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6619 2 [(2, 1), (3, 1), (1103, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1103 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6679 : Nat.Prime 6679 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6679 7 [(2, 1), (3, 2), (7, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6701 : Nat.Prime 6701 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6701 2 [(2, 2), (5, 2), (67, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_67 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6763 : Nat.Prime 6763 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6763 2 [(2, 1), (3, 1), (7, 2), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6977 : Nat.Prime 6977 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 6977 3 [(2, 6), (109, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_109 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7027 : Nat.Prime 7027 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7027 2 [(2, 1), (3, 1), (1171, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1171 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7039 : Nat.Prime 7039 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7039 3 [(2, 1), (3, 2), (17, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7043 : Nat.Prime 7043 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7043 2 [(2, 1), (7, 1), (503, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_503 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7103 : Nat.Prime 7103 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7103 5 [(2, 1), (53, 1), (67, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_67 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7177 : Nat.Prime 7177 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7177 10 [(2, 3), (3, 1), (13, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7297 : Nat.Prime 7297 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7297 5 [(2, 7), (3, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7499 : Nat.Prime 7499 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7499 2 [(2, 1), (23, 1), (163, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_163 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7541 : Nat.Prime 7541 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7541 2 [(2, 2), (5, 1), (13, 1), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7681 : Nat.Prime 7681 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7681 17 [(2, 9), (3, 1), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7717 : Nat.Prime 7717 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7717 2 [(2, 2), (3, 1), (643, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_643 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7741 : Nat.Prime 7741 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7741 7 [(2, 2), (3, 2), (5, 1), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7901 : Nat.Prime 7901 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7901 2 [(2, 2), (5, 2), (79, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_79 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7907 : Nat.Prime 7907 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7907 2 [(2, 1), (59, 1), (67, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_67 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7933 : Nat.Prime 7933 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 7933 2 [(2, 2), (3, 1), (661, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_661 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8171 : Nat.Prime 8171 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 13 8171 2 [(2, 1), (5, 1), (19, 1), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8273 : Nat.Prime 8273 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 8273 3 [(2, 4), (11, 1), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8287 : Nat.Prime 8287 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 8287 3 [(2, 1), (3, 1), (1381, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1381 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8641 : Nat.Prime 8641 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 8641 17 [(2, 6), (3, 3), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8737 : Nat.Prime 8737 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 8737 5 [(2, 5), (3, 1), (7, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8741 : Nat.Prime 8741 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 8741 2 [(2, 2), (5, 1), (19, 1), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9133 : Nat.Prime 9133 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 9133 6 [(2, 2), (3, 1), (761, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_761 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9209 : Nat.Prime 9209 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 9209 3 [(2, 3), (1151, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1151 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9293 : Nat.Prime 9293 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 9293 2 [(2, 2), (23, 1), (101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_101 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9439 : Nat.Prime 9439 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 9439 22 [(2, 1), (3, 1), (11, 2), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9539 : Nat.Prime 9539 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 9539 2 [(2, 1), (19, 1), (251, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_251 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9791 : Nat.Prime 9791 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 9791 11 [(2, 1), (5, 1), (11, 1), (89, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_89 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9851 : Nat.Prime 9851 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 9851 2 [(2, 1), (5, 2), (197, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_197 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9973 : Nat.Prime 9973 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 9973 11 [(2, 2), (3, 2), (277, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_277 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10331 : Nat.Prime 10331 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 10331 2 [(2, 1), (5, 1), (1033, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1033 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10357 : Nat.Prime 10357 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 10357 2 [(2, 2), (3, 1), (863, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_863 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10429 : Nat.Prime 10429 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 10429 7 [(2, 2), (3, 1), (11, 1), (79, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_79 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10513 : Nat.Prime 10513 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 10513 7 [(2, 4), (3, 2), (73, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_73 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10973 : Nat.Prime 10973 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 10973 2 [(2, 2), (13, 1), (211, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_211 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11119 : Nat.Prime 11119 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 11119 3 [(2, 1), (3, 1), (17, 1), (109, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_109 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11689 : Nat.Prime 11689 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 11689 7 [(2, 3), (3, 1), (487, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_487 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11699 : Nat.Prime 11699 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 11699 2 [(2, 1), (5849, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5849 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11933 : Nat.Prime 11933 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 11933 2 [(2, 2), (19, 1), (157, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_157 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11959 : Nat.Prime 11959 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 11959 3 [(2, 1), (3, 1), (1993, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1993 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12119 : Nat.Prime 12119 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 12119 7 [(2, 1), (73, 1), (83, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_83 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12163 : Nat.Prime 12163 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 12163 5 [(2, 1), (3, 1), (2027, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_2027 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12253 : Nat.Prime 12253 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 12253 2 [(2, 2), (3, 1), (1021, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1021 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12601 : Nat.Prime 12601 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 12601 11 [(2, 3), (3, 2), (5, 2), (7, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12619 : Nat.Prime 12619 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 12619 2 [(2, 1), (3, 2), (701, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_701 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12647 : Nat.Prime 12647 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 12647 5 [(2, 1), (6323, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_6323 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12689 : Nat.Prime 12689 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 12689 3 [(2, 4), (13, 1), (61, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_61 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12821 : Nat.Prime 12821 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 12821 2 [(2, 2), (5, 1), (641, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_641 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12823 : Nat.Prime 12823 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 12823 3 [(2, 1), (3, 1), (2137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_2137 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13037 : Nat.Prime 13037 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 13037 2 [(2, 2), (3259, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3259 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13313 : Nat.Prime 13313 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 13313 3 [(2, 10), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13553 : Nat.Prime 13553 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 13553 3 [(2, 4), (7, 1), (11, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13789 : Nat.Prime 13789 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 13789 7 [(2, 2), (3, 2), (383, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_383 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13901 : Nat.Prime 13901 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 13901 2 [(2, 2), (5, 2), (139, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_139 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14009 : Nat.Prime 14009 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 14009 3 [(2, 3), (17, 1), (103, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_103 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14207 : Nat.Prime 14207 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 14207 5 [(2, 1), (7103, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7103 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14281 : Nat.Prime 14281 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 14281 19 [(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14447 : Nat.Prime 14447 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 14447 5 [(2, 1), (31, 1), (233, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_233 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14591 : Nat.Prime 14591 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 14591 11 [(2, 1), (5, 1), (1459, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1459 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14593 : Nat.Prime 14593 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 14593 5 [(2, 8), (3, 1), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14669 : Nat.Prime 14669 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 14669 2 [(2, 2), (19, 1), (193, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_193 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14947 : Nat.Prime 14947 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 14947 2 [(2, 1), (3, 1), (47, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15083 : Nat.Prime 15083 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 15083 2 [(2, 1), (7541, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7541 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15289 : Nat.Prime 15289 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 15289 11 [(2, 3), (3, 1), (7, 2), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15619 : Nat.Prime 15619 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 15619 7 [(2, 1), (3, 1), (19, 1), (137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_137 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15661 : Nat.Prime 15661 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 15661 2 [(2, 2), (3, 3), (5, 1), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15739 : Nat.Prime 15739 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 15739 2 [(2, 1), (3, 1), (43, 1), (61, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_61 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15803 : Nat.Prime 15803 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 15803 2 [(2, 1), (7901, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7901 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15937 : Nat.Prime 15937 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 15937 7 [(2, 6), (3, 1), (83, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_83 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15991 : Nat.Prime 15991 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 15991 12 [(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_41 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16007 : Nat.Prime 16007 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 16007 5 [(2, 1), (53, 1), (151, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_151 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16127 : Nat.Prime 16127 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 16127 5 [(2, 1), (11, 1), (733, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_733 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16217 : Nat.Prime 16217 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 16217 3 [(2, 3), (2027, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_2027 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16319 : Nat.Prime 16319 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 14 16319 7 [(2, 1), (41, 1), (199, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_199 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16421 : Nat.Prime 16421 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 16421 2 [(2, 2), (5, 1), (821, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_821 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16547 : Nat.Prime 16547 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 16547 2 [(2, 1), (8273, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_8273 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16661 : Nat.Prime 16661 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 16661 10 [(2, 2), (5, 1), (7, 2), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16831 : Nat.Prime 16831 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 16831 6 [(2, 1), (3, 2), (5, 1), (11, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16879 : Nat.Prime 16879 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 16879 3 [(2, 1), (3, 1), (29, 1), (97, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_97 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16987 : Nat.Prime 16987 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 16987 3 [(2, 1), (3, 1), (19, 1), (149, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_149 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17117 : Nat.Prime 17117 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 17117 3 [(2, 2), (11, 1), (389, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_389 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17293 : Nat.Prime 17293 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 17293 7 [(2, 2), (3, 1), (11, 1), (131, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_131 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17359 : Nat.Prime 17359 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 17359 3 [(2, 1), (3, 1), (11, 1), (263, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_263 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17449 : Nat.Prime 17449 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 17449 14 [(2, 3), (3, 1), (727, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_727 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17471 : Nat.Prime 17471 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 17471 11 [(2, 1), (5, 1), (1747, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1747 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17683 : Nat.Prime 17683 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 17683 5 [(2, 1), (3, 1), (7, 1), (421, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_421 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17791 : Nat.Prime 17791 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 17791 3 [(2, 1), (3, 1), (5, 1), (593, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_593 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_18181 : Nat.Prime 18181 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 18181 2 [(2, 2), (3, 2), (5, 1), (101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_101 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_18307 : Nat.Prime 18307 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 18307 11 [(2, 1), (3, 4), (113, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_113 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_18917 : Nat.Prime 18917 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 18917 2 [(2, 2), (4729, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_4729 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19079 : Nat.Prime 19079 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 19079 7 [(2, 1), (9539, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_9539 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19121 : Nat.Prime 19121 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 19121 6 [(2, 4), (5, 1), (239, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_239 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19373 : Nat.Prime 19373 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 19373 2 [(2, 2), (29, 1), (167, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_167 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19441 : Nat.Prime 19441 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 19441 13 [(2, 4), (3, 5), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19813 : Nat.Prime 19813 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 19813 2 [(2, 2), (3, 1), (13, 1), (127, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_127 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_20113 : Nat.Prime 20113 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 20113 10 [(2, 4), (3, 1), (419, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_419 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_20353 : Nat.Prime 20353 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 20353 5 [(2, 7), (3, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_21017 : Nat.Prime 21017 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 21017 3 [(2, 3), (37, 1), (71, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_71 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_21023 : Nat.Prime 21023 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 21023 5 [(2, 1), (23, 1), (457, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_457 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_21107 : Nat.Prime 21107 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 21107 2 [(2, 1), (61, 1), (173, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_61 (PrimeCertificateTail.factors_prime_cons prime_173 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_21559 : Nat.Prime 21559 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 21559 15 [(2, 1), (3, 1), (3593, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_3593 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_21673 : Nat.Prime 21673 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 21673 10 [(2, 3), (3, 2), (7, 1), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_21803 : Nat.Prime 21803 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 21803 2 [(2, 1), (11, 1), (991, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_991 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23029 : Nat.Prime 23029 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 23029 2 [(2, 2), (3, 1), (19, 1), (101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_101 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23117 : Nat.Prime 23117 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 23117 2 [(2, 2), (5779, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5779 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23167 : Nat.Prime 23167 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 23167 3 [(2, 1), (3, 4), (11, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23311 : Nat.Prime 23311 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 23311 3 [(2, 1), (3, 2), (5, 1), (7, 1), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23473 : Nat.Prime 23473 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 23473 5 [(2, 4), (3, 2), (163, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_163 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23909 : Nat.Prime 23909 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 23909 2 [(2, 2), (43, 1), (139, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_139 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_24097 : Nat.Prime 24097 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 24097 5 [(2, 5), (3, 1), (251, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_251 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_24499 : Nat.Prime 24499 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 24499 2 [(2, 1), (3, 2), (1361, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1361 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_24953 : Nat.Prime 24953 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 24953 3 [(2, 3), (3119, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3119 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_24989 : Nat.Prime 24989 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 24989 2 [(2, 2), (6247, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_6247 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_25367 : Nat.Prime 25367 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 25367 5 [(2, 1), (11, 1), (1153, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_1153 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_25447 : Nat.Prime 25447 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 25447 3 [(2, 1), (3, 1), (4241, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_4241 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_25771 : Nat.Prime 25771 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 25771 2 [(2, 1), (3, 1), (5, 1), (859, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_859 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26261 : Nat.Prime 26261 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 26261 2 [(2, 2), (5, 1), (13, 1), (101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_101 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26371 : Nat.Prime 26371 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 26371 3 [(2, 1), (3, 2), (5, 1), (293, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_293 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26513 : Nat.Prime 26513 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 26513 3 [(2, 4), (1657, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1657 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26627 : Nat.Prime 26627 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 26627 2 [(2, 1), (13313, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13313 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26717 : Nat.Prime 26717 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 26717 2 [(2, 2), (6679, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_6679 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26723 : Nat.Prime 26723 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 26723 2 [(2, 1), (31, 1), (431, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_431 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26861 : Nat.Prime 26861 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 26861 2 [(2, 2), (5, 1), (17, 1), (79, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_79 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_27431 : Nat.Prime 27431 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 27431 17 [(2, 1), (5, 1), (13, 1), (211, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_211 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_28859 : Nat.Prime 28859 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 28859 2 [(2, 1), (47, 1), (307, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_307 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_29297 : Nat.Prime 29297 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 29297 3 [(2, 4), (1831, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1831 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_29339 : Nat.Prime 29339 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 29339 2 [(2, 1), (14669, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_14669 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_29423 : Nat.Prime 29423 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 29423 5 [(2, 1), (47, 1), (313, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_313 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_30119 : Nat.Prime 30119 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 30119 11 [(2, 1), (11, 1), (37, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_30313 : Nat.Prime 30313 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 30313 5 [(2, 3), (3, 2), (421, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_421 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_30509 : Nat.Prime 30509 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 30509 2 [(2, 2), (29, 1), (263, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_263 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_30529 : Nat.Prime 30529 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 30529 13 [(2, 6), (3, 2), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_30817 : Nat.Prime 30817 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 30817 5 [(2, 5), (3, 2), (107, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_107 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_30869 : Nat.Prime 30869 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 30869 2 [(2, 2), (7717, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7717 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_30941 : Nat.Prime 30941 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 30941 2 [(2, 2), (5, 1), (7, 1), (13, 1), (17, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_31147 : Nat.Prime 31147 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 31147 2 [(2, 1), (3, 1), (29, 1), (179, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_179 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_31607 : Nat.Prime 31607 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 31607 5 [(2, 1), (15803, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_15803 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_31729 : Nat.Prime 31729 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 31729 7 [(2, 4), (3, 1), (661, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_661 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_32083 : Nat.Prime 32083 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 15 32083 2 [(2, 1), (3, 1), (5347, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5347 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_32833 : Nat.Prime 32833 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 32833 5 [(2, 6), (3, 3), (19, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_32999 : Nat.Prime 32999 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 32999 7 [(2, 1), (7, 1), (2357, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_2357 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_33083 : Nat.Prime 33083 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 33083 2 [(2, 1), (7, 1), (17, 1), (139, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_139 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_33403 : Nat.Prime 33403 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 33403 3 [(2, 1), (3, 1), (19, 1), (293, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_293 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_34591 : Nat.Prime 34591 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 34591 3 [(2, 1), (3, 1), (5, 1), (1153, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1153 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_35831 : Nat.Prime 35831 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 35831 11 [(2, 1), (5, 1), (3583, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_3583 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_35837 : Nat.Prime 35837 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 35837 2 [(2, 2), (17, 2), (31, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_31 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_36251 : Nat.Prime 36251 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 36251 2 [(2, 1), (5, 4), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_36761 : Nat.Prime 36761 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 36761 6 [(2, 3), (5, 1), (919, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_919 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_36899 : Nat.Prime 36899 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 36899 2 [(2, 1), (19, 1), (971, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_971 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_38747 : Nat.Prime 38747 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 38747 2 [(2, 1), (19373, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19373 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_39157 : Nat.Prime 39157 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 39157 6 [(2, 2), (3, 1), (13, 1), (251, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_251 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_39233 : Nat.Prime 39233 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 39233 3 [(2, 6), (613, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_613 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_40961 : Nat.Prime 40961 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 40961 3 [(2, 13), (5, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_41381 : Nat.Prime 41381 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 41381 3 [(2, 2), (5, 1), (2069, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_2069 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_42221 : Nat.Prime 42221 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 42221 2 [(2, 2), (5, 1), (2111, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_2111 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_42257 : Nat.Prime 42257 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 42257 3 [(2, 4), (19, 1), (139, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_139 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_42491 : Nat.Prime 42491 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 42491 2 [(2, 1), (5, 1), (7, 1), (607, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_607 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_42967 : Nat.Prime 42967 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 42967 3 [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_31 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_43063 : Nat.Prime 43063 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 43063 3 [(2, 1), (3, 1), (7177, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7177 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_43331 : Nat.Prime 43331 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 43331 2 [(2, 1), (5, 1), (7, 1), (619, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_619 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_44621 : Nat.Prime 44621 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 44621 2 [(2, 2), (5, 1), (23, 1), (97, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_97 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_45013 : Nat.Prime 45013 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 45013 2 [(2, 2), (3, 1), (11, 2), (31, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_31 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_46853 : Nat.Prime 46853 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 46853 2 [(2, 2), (13, 1), (17, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_47939 : Nat.Prime 47939 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 47939 2 [(2, 1), (11, 1), (2179, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_2179 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_48647 : Nat.Prime 48647 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 48647 5 [(2, 1), (13, 1), (1871, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_1871 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_48731 : Nat.Prime 48731 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 48731 6 [(2, 1), (5, 1), (11, 1), (443, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_443 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_49333 : Nat.Prime 49333 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 49333 2 [(2, 2), (3, 1), (4111, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_4111 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_50909 : Nat.Prime 50909 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 50909 2 [(2, 2), (11, 1), (13, 1), (89, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_89 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_51349 : Nat.Prime 51349 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 51349 10 [(2, 2), (3, 1), (11, 1), (389, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_389 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_52369 : Nat.Prime 52369 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 52369 13 [(2, 4), (3, 1), (1091, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1091 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_53899 : Nat.Prime 53899 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 53899 2 [(2, 1), (3, 1), (13, 1), (691, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_691 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_55441 : Nat.Prime 55441 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 55441 38 [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_56093 : Nat.Prime 56093 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 56093 2 [(2, 2), (37, 1), (379, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_379 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_56401 : Nat.Prime 56401 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 56401 13 [(2, 4), (3, 1), (5, 2), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_56533 : Nat.Prime 56533 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 56533 5 [(2, 2), (3, 1), (7, 1), (673, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_673 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_57791 : Nat.Prime 57791 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 57791 26 [(2, 1), (5, 1), (5779, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_5779 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_58199 : Nat.Prime 58199 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 58199 7 [(2, 1), (7, 1), (4157, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_4157 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_58411 : Nat.Prime 58411 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 58411 2 [(2, 1), (3, 2), (5, 1), (11, 1), (59, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_59 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_59107 : Nat.Prime 59107 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 59107 2 [(2, 1), (3, 1), (9851, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_9851 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_60091 : Nat.Prime 60091 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 60091 2 [(2, 1), (3, 1), (5, 1), (2003, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_2003 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_60251 : Nat.Prime 60251 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 60251 6 [(2, 1), (5, 3), (241, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_241 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_60413 : Nat.Prime 60413 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 60413 2 [(2, 2), (11, 1), (1373, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_1373 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_61681 : Nat.Prime 61681 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 61681 29 [(2, 4), (3, 1), (5, 1), (257, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_257 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_63199 : Nat.Prime 63199 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 63199 3 [(2, 1), (3, 2), (3511, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_3511 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_63541 : Nat.Prime 63541 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 16 63541 2 [(2, 2), (3, 2), (5, 1), (353, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_353 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_69739 : Nat.Prime 69739 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 69739 2 [(2, 1), (3, 1), (59, 1), (197, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_197 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_71359 : Nat.Prime 71359 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 71359 6 [(2, 1), (3, 1), (7, 1), (1699, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_1699 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_71707 : Nat.Prime 71707 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 71707 2 [(2, 1), (3, 1), (17, 1), (19, 1), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_72379 : Nat.Prime 72379 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 72379 2 [(2, 1), (3, 2), (4021, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_4021 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_72503 : Nat.Prime 72503 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 72503 5 [(2, 1), (36251, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_36251 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_73523 : Nat.Prime 73523 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 73523 2 [(2, 1), (36761, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_36761 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_77291 : Nat.Prime 77291 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 77291 2 [(2, 1), (5, 1), (59, 1), (131, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_131 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_78781 : Nat.Prime 78781 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 78781 10 [(2, 2), (3, 1), (5, 1), (13, 1), (101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_101 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_80263 : Nat.Prime 80263 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 80263 3 [(2, 1), (3, 2), (7, 3), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_82361 : Nat.Prime 82361 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 82361 3 [(2, 3), (5, 1), (29, 1), (71, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_71 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_83407 : Nat.Prime 83407 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 83407 5 [(2, 1), (3, 1), (13901, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13901 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_84443 : Nat.Prime 84443 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 84443 2 [(2, 1), (42221, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_42221 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_85577 : Nat.Prime 85577 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 85577 3 [(2, 3), (19, 1), (563, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_563 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_86171 : Nat.Prime 86171 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 86171 7 [(2, 1), (5, 1), (7, 1), (1231, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_1231 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_87547 : Nat.Prime 87547 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 87547 2 [(2, 1), (3, 1), (14591, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_14591 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_87559 : Nat.Prime 87559 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 87559 3 [(2, 1), (3, 1), (14593, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_14593 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_92623 : Nat.Prime 92623 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 92623 11 [(2, 1), (3, 1), (43, 1), (359, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_359 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_92669 : Nat.Prime 92669 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 92669 2 [(2, 2), (23167, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23167 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_92809 : Nat.Prime 92809 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 92809 14 [(2, 3), (3, 2), (1289, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1289 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_97463 : Nat.Prime 97463 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 97463 5 [(2, 1), (48731, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_48731 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_97961 : Nat.Prime 97961 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 97961 3 [(2, 3), (5, 1), (31, 1), (79, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_79 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_98669 : Nat.Prime 98669 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 98669 2 [(2, 2), (17, 1), (1451, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_1451 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_101347 : Nat.Prime 101347 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 101347 2 [(2, 1), (3, 1), (7, 1), (19, 1), (127, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_127 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_101681 : Nat.Prime 101681 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 101681 6 [(2, 4), (5, 1), (31, 1), (41, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_41 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_101957 : Nat.Prime 101957 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 101957 2 [(2, 2), (71, 1), (359, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_359 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_107449 : Nat.Prime 107449 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 107449 7 [(2, 3), (3, 1), (11, 2), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_109843 : Nat.Prime 109843 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 109843 2 [(2, 1), (3, 1), (18307, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_18307 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_110641 : Nat.Prime 110641 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 110641 13 [(2, 4), (3, 1), (5, 1), (461, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_461 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_113657 : Nat.Prime 113657 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 113657 3 [(2, 3), (14207, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_14207 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_119921 : Nat.Prime 119921 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 119921 3 [(2, 4), (5, 1), (1499, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1499 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_122453 : Nat.Prime 122453 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 122453 2 [(2, 2), (11, 3), (23, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_23 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_122719 : Nat.Prime 122719 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 122719 3 [(2, 1), (3, 1), (113, 1), (181, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_113 (PrimeCertificateTail.factors_prime_cons prime_181 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_122921 : Nat.Prime 122921 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 122921 3 [(2, 3), (5, 1), (7, 1), (439, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_439 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_123269 : Nat.Prime 123269 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 123269 2 [(2, 2), (30817, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_30817 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_126257 : Nat.Prime 126257 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 126257 3 [(2, 4), (13, 1), (607, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_607 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_128519 : Nat.Prime 128519 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 128519 23 [(2, 1), (13, 1), (4943, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_4943 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_130633 : Nat.Prime 130633 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 17 130633 10 [(2, 3), (3, 1), (5443, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5443 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_138289 : Nat.Prime 138289 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 138289 11 [(2, 4), (3, 1), (43, 1), (67, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_67 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_138599 : Nat.Prime 138599 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 138599 23 [(2, 1), (23, 2), (131, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_131 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_139303 : Nat.Prime 139303 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 139303 6 [(2, 1), (3, 2), (71, 1), (109, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_109 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_140053 : Nat.Prime 140053 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 140053 5 [(2, 2), (3, 1), (11, 1), (1061, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_1061 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_141761 : Nat.Prime 141761 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 141761 3 [(2, 6), (5, 1), (443, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_443 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_142787 : Nat.Prime 142787 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 142787 2 [(2, 1), (7, 2), (31, 1), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_145007 : Nat.Prime 145007 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 145007 5 [(2, 1), (72503, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_72503 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_147047 : Nat.Prime 147047 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 147047 5 [(2, 1), (73523, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_73523 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_155137 : Nat.Prime 155137 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 155137 13 [(2, 9), (3, 1), (101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_101 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_163211 : Nat.Prime 163211 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 163211 6 [(2, 1), (5, 1), (19, 1), (859, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_859 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_163771 : Nat.Prime 163771 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 163771 10 [(2, 1), (3, 1), (5, 1), (53, 1), (103, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_103 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_164581 : Nat.Prime 164581 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 164581 10 [(2, 2), (3, 1), (5, 1), (13, 1), (211, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_211 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_164587 : Nat.Prime 164587 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 164587 2 [(2, 1), (3, 1), (27431, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_27431 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_180337 : Nat.Prime 180337 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 180337 5 [(2, 4), (3, 1), (13, 1), (17, 2)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_17 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_181361 : Nat.Prime 181361 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 181361 3 [(2, 4), (5, 1), (2267, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_2267 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_181717 : Nat.Prime 181717 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 181717 6 [(2, 2), (3, 1), (19, 1), (797, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_797 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_188369 : Nat.Prime 188369 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 188369 3 [(2, 4), (61, 1), (193, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_61 (PrimeCertificateTail.factors_prime_cons prime_193 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_191459 : Nat.Prime 191459 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 191459 2 [(2, 1), (29, 1), (3301, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_3301 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_196657 : Nat.Prime 196657 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 196657 7 [(2, 4), (3, 1), (17, 1), (241, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_241 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_199211 : Nat.Prime 199211 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 199211 2 [(2, 1), (5, 1), (11, 1), (1811, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_1811 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_201701 : Nat.Prime 201701 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 201701 2 [(2, 2), (5, 2), (2017, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_2017 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_201767 : Nat.Prime 201767 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 201767 5 [(2, 1), (79, 1), (1277, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_79 (PrimeCertificateTail.factors_prime_cons prime_1277 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_203363 : Nat.Prime 203363 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 203363 2 [(2, 1), (101681, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_101681 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_209311 : Nat.Prime 209311 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 209311 11 [(2, 1), (3, 1), (5, 1), (6977, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_6977 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_220783 : Nat.Prime 220783 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 220783 5 [(2, 1), (3, 1), (31, 1), (1187, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_1187 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_231481 : Nat.Prime 231481 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 231481 7 [(2, 3), (3, 2), (5, 1), (643, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_643 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_231839 : Nat.Prime 231839 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 231839 11 [(2, 1), (19, 1), (6101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_6101 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_236429 : Nat.Prime 236429 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 236429 2 [(2, 2), (59107, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_59107 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_239843 : Nat.Prime 239843 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 239843 2 [(2, 1), (119921, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_119921 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_240017 : Nat.Prime 240017 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 240017 3 [(2, 4), (7, 1), (2143, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_2143 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_244637 : Nat.Prime 244637 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 244637 2 [(2, 2), (7, 1), (8737, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_8737 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_248683 : Nat.Prime 248683 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 248683 2 [(2, 1), (3, 1), (7, 1), (31, 1), (191, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_191 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_254291 : Nat.Prime 254291 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 254291 2 [(2, 1), (5, 1), (59, 1), (431, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_431 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_258697 : Nat.Prime 258697 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 258697 10 [(2, 3), (3, 2), (3593, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_3593 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_259271 : Nat.Prime 259271 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 259271 11 [(2, 1), (5, 1), (11, 1), (2357, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_2357 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_260011 : Nat.Prime 260011 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 18 260011 3 [(2, 1), (3, 5), (5, 1), (107, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_107 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_279649 : Nat.Prime 279649 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 279649 7 [(2, 5), (3, 2), (971, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_971 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_280229 : Nat.Prime 280229 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 280229 2 [(2, 2), (13, 1), (17, 1), (317, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_317 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_286453 : Nat.Prime 286453 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 286453 2 [(2, 2), (3, 2), (73, 1), (109, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_109 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_294131 : Nat.Prime 294131 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 294131 2 [(2, 1), (5, 1), (67, 1), (439, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_67 (PrimeCertificateTail.factors_prime_cons prime_439 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_300497 : Nat.Prime 300497 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 300497 3 [(2, 4), (7, 1), (2683, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_2683 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_305497 : Nat.Prime 305497 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 305497 5 [(2, 3), (3, 2), (4243, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_4243 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_317087 : Nat.Prime 317087 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 317087 7 [(2, 1), (7, 1), (11, 1), (29, 1), (71, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_71 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_318743 : Nat.Prime 318743 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 318743 5 [(2, 1), (31, 1), (53, 1), (97, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_97 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_318919 : Nat.Prime 318919 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 318919 6 [(2, 1), (3, 1), (23, 1), (2311, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_2311 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_323101 : Nat.Prime 323101 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 323101 10 [(2, 2), (3, 2), (5, 2), (359, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_359 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_326903 : Nat.Prime 326903 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 326903 5 [(2, 1), (79, 1), (2069, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_79 (PrimeCertificateTail.factors_prime_cons prime_2069 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_327689 : Nat.Prime 327689 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 327689 3 [(2, 3), (40961, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_40961 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_331997 : Nat.Prime 331997 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 331997 2 [(2, 2), (7, 1), (71, 1), (167, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_167 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_336577 : Nat.Prime 336577 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 336577 7 [(2, 6), (3, 1), (1753, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1753 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_338407 : Nat.Prime 338407 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 338407 3 [(2, 1), (3, 1), (56401, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_56401 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_347167 : Nat.Prime 347167 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 347167 3 [(2, 1), (3, 4), (2143, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_2143 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_349667 : Nat.Prime 349667 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 349667 2 [(2, 1), (359, 1), (487, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_359 (PrimeCertificateTail.factors_prime_cons prime_487 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_353333 : Nat.Prime 353333 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 353333 2 [(2, 2), (7, 1), (12619, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_12619 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_355139 : Nat.Prime 355139 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 355139 2 [(2, 1), (7, 1), (25367, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_25367 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_362723 : Nat.Prime 362723 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 362723 2 [(2, 1), (181361, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_181361 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_362801 : Nat.Prime 362801 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 362801 6 [(2, 4), (5, 2), (907, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_907 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_370493 : Nat.Prime 370493 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 370493 2 [(2, 2), (92623, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_92623 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_371237 : Nat.Prime 371237 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 371237 2 [(2, 2), (92809, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_92809 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_389041 : Nat.Prime 389041 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 389041 31 [(2, 4), (3, 1), (5, 1), (1621, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1621 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_393611 : Nat.Prime 393611 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 393611 2 [(2, 1), (5, 1), (7, 1), (5623, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_5623 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_398423 : Nat.Prime 398423 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 398423 5 [(2, 1), (199211, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_199211 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_399983 : Nat.Prime 399983 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 399983 5 [(2, 1), (11, 1), (18181, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_18181 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_408433 : Nat.Prime 408433 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 408433 5 [(2, 4), (3, 1), (67, 1), (127, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_67 (PrimeCertificateTail.factors_prime_cons prime_127 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_414451 : Nat.Prime 414451 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 414451 3 [(2, 1), (3, 3), (5, 2), (307, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_307 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_418339 : Nat.Prime 418339 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 418339 3 [(2, 1), (3, 3), (61, 1), (127, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_61 (PrimeCertificateTail.factors_prime_cons prime_127 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_428143 : Nat.Prime 428143 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 428143 3 [(2, 1), (3, 1), (11, 1), (13, 1), (499, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_499 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_437881 : Nat.Prime 437881 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 437881 7 [(2, 3), (3, 1), (5, 1), (41, 1), (89, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_89 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_445447 : Nat.Prime 445447 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 445447 6 [(2, 1), (3, 3), (73, 1), (113, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_113 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_488473 : Nat.Prime 488473 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 488473 5 [(2, 3), (3, 1), (20353, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_20353 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_492631 : Nat.Prime 492631 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 492631 3 [(2, 1), (3, 1), (5, 1), (16421, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_16421 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_494167 : Nat.Prime 494167 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 494167 3 [(2, 1), (3, 1), (82361, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_82361 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_503551 : Nat.Prime 503551 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 503551 6 [(2, 1), (3, 3), (5, 2), (373, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_373 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_516199 : Nat.Prime 516199 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 19 516199 3 [(2, 1), (3, 1), (227, 1), (379, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_227 (PrimeCertificateTail.factors_prime_cons prime_379 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_525649 : Nat.Prime 525649 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 525649 7 [(2, 4), (3, 1), (47, 1), (233, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_233 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_540157 : Nat.Prime 540157 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 540157 6 [(2, 2), (3, 1), (45013, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_45013 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_549163 : Nat.Prime 549163 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 549163 5 [(2, 1), (3, 2), (30509, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_30509 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_549193 : Nat.Prime 549193 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 549193 5 [(2, 3), (3, 1), (7, 2), (467, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_467 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_560459 : Nat.Prime 560459 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 560459 2 [(2, 1), (280229, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_280229 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_575611 : Nat.Prime 575611 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 575611 2 [(2, 1), (3, 1), (5, 1), (7, 1), (2741, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_2741 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_588811 : Nat.Prime 588811 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 588811 3 [(2, 1), (3, 1), (5, 1), (19, 1), (1033, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_1033 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_602603 : Nat.Prime 602603 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 602603 5 [(2, 1), (7, 2), (11, 1), (13, 1), (43, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_43 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_616481 : Nat.Prime 616481 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 616481 3 [(2, 5), (5, 1), (3853, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_3853 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_620549 : Nat.Prime 620549 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 620549 2 [(2, 2), (155137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_155137 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_622549 : Nat.Prime 622549 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 622549 2 [(2, 2), (3, 2), (17293, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17293 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_627329 : Nat.Prime 627329 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 627329 3 [(2, 7), (13, 2), (29, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_29 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_632351 : Nat.Prime 632351 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 632351 11 [(2, 1), (5, 2), (12647, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_12647 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_639719 : Nat.Prime 639719 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 639719 11 [(2, 1), (499, 1), (641, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_499 (PrimeCertificateTail.factors_prime_cons prime_641 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_663049 : Nat.Prime 663049 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 663049 11 [(2, 3), (3, 2), (9209, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_9209 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_681943 : Nat.Prime 681943 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 681943 5 [(2, 1), (3, 1), (113657, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_113657 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_683843 : Nat.Prime 683843 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 683843 2 [(2, 1), (17, 1), (20113, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_20113 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_697447 : Nat.Prime 697447 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 697447 5 [(2, 1), (3, 2), (38747, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_38747 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_702983 : Nat.Prime 702983 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 702983 5 [(2, 1), (7, 1), (149, 1), (337, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_149 (PrimeCertificateTail.factors_prime_cons prime_337 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_716621 : Nat.Prime 716621 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 716621 2 [(2, 2), (5, 1), (35831, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_35831 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_725603 : Nat.Prime 725603 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 725603 2 [(2, 1), (362801, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_362801 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_726527 : Nat.Prime 726527 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 726527 5 [(2, 1), (47, 1), (59, 1), (131, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_131 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_740141 : Nat.Prime 740141 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 740141 3 [(2, 2), (5, 1), (23, 1), (1609, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_1609 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_773407 : Nat.Prime 773407 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 773407 3 [(2, 1), (3, 2), (42967, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_42967 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_778091 : Nat.Prime 778091 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 778091 2 [(2, 1), (5, 1), (17, 1), (23, 1), (199, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_199 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_787811 : Nat.Prime 787811 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 787811 6 [(2, 1), (5, 1), (78781, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_78781 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_852613 : Nat.Prime 852613 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 852613 2 [(2, 2), (3, 1), (227, 1), (313, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_227 (PrimeCertificateTail.factors_prime_cons prime_313 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_885623 : Nat.Prime 885623 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 885623 5 [(2, 1), (257, 1), (1723, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_257 (PrimeCertificateTail.factors_prime_cons prime_1723 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_923449 : Nat.Prime 923449 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 923449 22 [(2, 3), (3, 1), (109, 1), (353, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_109 (PrimeCertificateTail.factors_prime_cons prime_353 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_934399 : Nat.Prime 934399 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 934399 6 [(2, 1), (3, 2), (23, 1), (37, 1), (61, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_61 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_935423 : Nat.Prime 935423 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 935423 5 [(2, 1), (43, 1), (73, 1), (149, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_149 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_961109 : Nat.Prime 961109 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 961109 2 [(2, 2), (241, 1), (997, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_241 (PrimeCertificateTail.factors_prime_cons prime_997 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_965161 : Nat.Prime 965161 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 965161 11 [(2, 3), (3, 2), (5, 1), (7, 1), (383, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_383 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_984407 : Nat.Prime 984407 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 984407 5 [(2, 1), (509, 1), (967, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_509 (PrimeCertificateTail.factors_prime_cons prime_967 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_987523 : Nat.Prime 987523 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 987523 3 [(2, 1), (3, 1), (164587, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_164587 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1023301 : Nat.Prime 1023301 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 1023301 10 [(2, 2), (3, 3), (5, 2), (379, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_379 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1034419 : Nat.Prime 1034419 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 20 1034419 7 [(2, 1), (3, 1), (7, 1), (11, 1), (2239, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_2239 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1090303 : Nat.Prime 1090303 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1090303 7 [(2, 1), (3, 1), (181717, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_181717 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1105891 : Nat.Prime 1105891 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1105891 2 [(2, 1), (3, 1), (5, 1), (191, 1), (193, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_191 (PrimeCertificateTail.factors_prime_cons prime_193 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1138433 : Nat.Prime 1138433 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1138433 3 [(2, 8), (4447, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_4447 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1152757 : Nat.Prime 1152757 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1152757 5 [(2, 2), (3, 2), (11, 1), (41, 1), (71, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_71 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1158301 : Nat.Prime 1158301 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1158301 6 [(2, 2), (3, 4), (5, 2), (11, 1), (13, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_13 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1186051 : Nat.Prime 1186051 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1186051 2 [(2, 1), (3, 1), (5, 2), (7907, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7907 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1251841 : Nat.Prime 1251841 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1251841 11 [(2, 9), (3, 1), (5, 1), (163, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_163 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1262929 : Nat.Prime 1262929 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1262929 11 [(2, 4), (3, 1), (83, 1), (317, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_83 (PrimeCertificateTail.factors_prime_cons prime_317 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1264561 : Nat.Prime 1264561 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1264561 23 [(2, 4), (3, 1), (5, 1), (11, 1), (479, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_479 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1288423 : Nat.Prime 1288423 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1288423 3 [(2, 1), (3, 2), (31, 1), (2309, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_2309 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1298371 : Nat.Prime 1298371 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1298371 3 [(2, 1), (3, 1), (5, 1), (113, 1), (383, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_113 (PrimeCertificateTail.factors_prime_cons prime_383 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1367687 : Nat.Prime 1367687 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1367687 5 [(2, 1), (683843, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_683843 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1372043 : Nat.Prime 1372043 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1372043 2 [(2, 1), (7, 1), (23, 1), (4261, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_4261 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1374473 : Nat.Prime 1374473 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1374473 3 [(2, 3), (11, 1), (15619, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_15619 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1416167 : Nat.Prime 1416167 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1416167 5 [(2, 1), (71, 1), (9973, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_9973 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1425121 : Nat.Prime 1425121 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1425121 7 [(2, 5), (3, 1), (5, 1), (2969, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_2969 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1465259 : Nat.Prime 1465259 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1465259 2 [(2, 1), (41, 1), (107, 1), (167, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_107 (PrimeCertificateTail.factors_prime_cons prime_167 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1503767 : Nat.Prime 1503767 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1503767 5 [(2, 1), (11, 1), (29, 1), (2357, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_2357 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1515541 : Nat.Prime 1515541 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1515541 2 [(2, 2), (3, 1), (5, 1), (13, 1), (29, 1), (67, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_67 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1518383 : Nat.Prime 1518383 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1518383 5 [(2, 1), (29, 1), (47, 1), (557, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_557 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1524493 : Nat.Prime 1524493 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1524493 5 [(2, 2), (3, 2), (17, 1), (47, 1), (53, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_53 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1588051 : Nat.Prime 1588051 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1588051 10 [(2, 1), (3, 2), (5, 2), (3529, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_3529 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1818781 : Nat.Prime 1818781 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1818781 10 [(2, 2), (3, 1), (5, 1), (30313, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_30313 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1856363 : Nat.Prime 1856363 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1856363 2 [(2, 1), (89, 1), (10429, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_89 (PrimeCertificateTail.factors_prime_cons prime_10429 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1899901 : Nat.Prime 1899901 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1899901 10 [(2, 2), (3, 2), (5, 2), (2111, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_2111 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1926299 : Nat.Prime 1926299 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 1926299 2 [(2, 1), (11, 1), (87559, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_87559 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2005447 : Nat.Prime 2005447 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 2005447 11 [(2, 1), (3, 1), (83, 1), (4027, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_83 (PrimeCertificateTail.factors_prime_cons prime_4027 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2057791 : Nat.Prime 2057791 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 21 2057791 3 [(2, 1), (3, 1), (5, 1), (7, 1), (41, 1), (239, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_239 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2101129 : Nat.Prime 2101129 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2101129 17 [(2, 3), (3, 1), (87547, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_87547 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2228189 : Nat.Prime 2228189 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2228189 2 [(2, 2), (277, 1), (2011, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_277 (PrimeCertificateTail.factors_prime_cons prime_2011 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2253409 : Nat.Prime 2253409 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2253409 26 [(2, 5), (3, 1), (23473, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23473 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2260429 : Nat.Prime 2260429 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2260429 2 [(2, 2), (3, 1), (188369, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_188369 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2307103 : Nat.Prime 2307103 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2307103 5 [(2, 1), (3, 1), (7, 1), (163, 1), (337, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_163 (PrimeCertificateTail.factors_prime_cons prime_337 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2317813 : Nat.Prime 2317813 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2317813 15 [(2, 2), (3, 1), (7, 1), (41, 1), (673, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_673 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2589551 : Nat.Prime 2589551 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2589551 23 [(2, 1), (5, 2), (67, 1), (773, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_67 (PrimeCertificateTail.factors_prime_cons prime_773 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2694973 : Nat.Prime 2694973 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2694973 5 [(2, 2), (3, 1), (7, 1), (32083, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_32083 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2711827 : Nat.Prime 2711827 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2711827 2 [(2, 1), (3, 3), (13, 1), (3863, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_3863 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2720881 : Nat.Prime 2720881 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2720881 26 [(2, 4), (3, 2), (5, 1), (3779, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_3779 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2781983 : Nat.Prime 2781983 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2781983 5 [(2, 1), (7, 1), (17, 1), (11689, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_11689 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2862703 : Nat.Prime 2862703 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2862703 5 [(2, 1), (3, 4), (41, 1), (431, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_431 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2930519 : Nat.Prime 2930519 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2930519 7 [(2, 1), (1465259, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1465259 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2932409 : Nat.Prime 2932409 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2932409 3 [(2, 3), (23, 1), (15937, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_15937 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2960071 : Nat.Prime 2960071 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 2960071 6 [(2, 1), (3, 1), (5, 1), (98669, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_98669 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3052783 : Nat.Prime 3052783 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3052783 3 [(2, 1), (3, 3), (56533, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_56533 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3087323 : Nat.Prime 3087323 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3087323 2 [(2, 1), (7, 1), (103, 1), (2141, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_103 (PrimeCertificateTail.factors_prime_cons prime_2141 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3103391 : Nat.Prime 3103391 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3103391 7 [(2, 1), (5, 1), (23, 1), (103, 1), (131, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_103 (PrimeCertificateTail.factors_prime_cons prime_131 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3240943 : Nat.Prime 3240943 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3240943 6 [(2, 1), (3, 1), (540157, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_540157 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3269537 : Nat.Prime 3269537 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3269537 3 [(2, 5), (83, 1), (1231, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_83 (PrimeCertificateTail.factors_prime_cons prime_1231 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3298811 : Nat.Prime 3298811 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3298811 2 [(2, 1), (5, 1), (107, 1), (3083, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_107 (PrimeCertificateTail.factors_prime_cons prime_3083 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3801937 : Nat.Prime 3801937 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3801937 7 [(2, 4), (3, 1), (103, 1), (769, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_103 (PrimeCertificateTail.factors_prime_cons prime_769 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3847303 : Nat.Prime 3847303 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3847303 3 [(2, 1), (3, 2), (23, 1), (9293, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_9293 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3907121 : Nat.Prime 3907121 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3907121 6 [(2, 4), (5, 1), (7, 1), (6977, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_6977 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3966007 : Nat.Prime 3966007 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3966007 3 [(2, 1), (3, 1), (11, 1), (60091, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_60091 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3985213 : Nat.Prime 3985213 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3985213 2 [(2, 2), (3, 1), (7, 1), (11, 1), (19, 1), (227, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_227 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3987259 : Nat.Prime 3987259 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 3987259 2 [(2, 1), (3, 1), (11, 1), (60413, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_60413 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4035149 : Nat.Prime 4035149 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 4035149 2 [(2, 2), (13, 1), (73, 1), (1063, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_1063 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4142701 : Nat.Prime 4142701 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 4142701 2 [(2, 2), (3, 2), (5, 2), (4603, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_4603 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4191857 : Nat.Prime 4191857 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 22 4191857 3 [(2, 4), (19, 1), (13789, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_13789 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4408309 : Nat.Prime 4408309 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 4408309 6 [(2, 2), (3, 2), (122453, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_122453 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4440847 : Nat.Prime 4440847 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 4440847 5 [(2, 1), (3, 1), (740141, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_740141 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4463497 : Nat.Prime 4463497 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 4463497 10 [(2, 3), (3, 2), (47, 1), (1319, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_1319 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4605409 : Nat.Prime 4605409 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 4605409 17 [(2, 5), (3, 2), (15991, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_15991 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4647287 : Nat.Prime 4647287 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 4647287 5 [(2, 1), (7, 1), (19, 1), (17471, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_17471 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4742831 : Nat.Prime 4742831 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 4742831 7 [(2, 1), (5, 1), (17, 1), (23, 1), (1213, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_1213 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4742981 : Nat.Prime 4742981 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 4742981 2 [(2, 2), (5, 1), (11, 1), (21559, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_21559 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5059993 : Nat.Prime 5059993 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 5059993 5 [(2, 3), (3, 1), (7, 1), (30119, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_30119 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5733919 : Nat.Prime 5733919 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 5733919 3 [(2, 1), (3, 2), (461, 1), (691, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_461 (PrimeCertificateTail.factors_prime_cons prime_691 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6139807 : Nat.Prime 6139807 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 6139807 5 [(2, 1), (3, 1), (1023301, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1023301 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6512729 : Nat.Prime 6512729 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 6512729 3 [(2, 3), (31, 1), (26261, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_26261 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6541819 : Nat.Prime 6541819 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 6541819 2 [(2, 1), (3, 1), (1090303, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1090303 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7250501 : Nat.Prime 7250501 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 7250501 2 [(2, 2), (5, 3), (17, 1), (853, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_853 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7416361 : Nat.Prime 7416361 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 7416361 11 [(2, 3), (3, 5), (5, 1), (7, 1), (109, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_109 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7446589 : Nat.Prime 7446589 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 7446589 2 [(2, 2), (3, 1), (620549, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_620549 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7557493 : Nat.Prime 7557493 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 7557493 6 [(2, 2), (3, 1), (389, 1), (1619, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_389 (PrimeCertificateTail.factors_prime_cons prime_1619 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7822391 : Nat.Prime 7822391 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 7822391 11 [(2, 1), (5, 1), (41, 1), (19079, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_19079 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7882097 : Nat.Prime 7882097 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 23 7882097 3 [(2, 4), (492631, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_492631 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8435797 : Nat.Prime 8435797 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 8435797 2 [(2, 2), (3, 1), (702983, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_702983 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8454217 : Nat.Prime 8454217 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 8454217 15 [(2, 3), (3, 1), (131, 1), (2689, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_131 (PrimeCertificateTail.factors_prime_cons prime_2689 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8784221 : Nat.Prime 8784221 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 8784221 2 [(2, 2), (5, 1), (53, 1), (8287, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_8287 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9022603 : Nat.Prime 9022603 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 9022603 2 [(2, 1), (3, 1), (1503767, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1503767 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9091343 : Nat.Prime 9091343 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 9091343 7 [(2, 1), (13, 1), (349667, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_349667 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9256763 : Nat.Prime 9256763 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 9256763 2 [(2, 1), (19, 2), (12821, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_12821 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9258961 : Nat.Prime 9258961 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 9258961 14 [(2, 4), (3, 1), (5, 1), (173, 1), (223, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_173 (PrimeCertificateTail.factors_prime_cons prime_223 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9276671 : Nat.Prime 9276671 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 9276671 19 [(2, 1), (5, 1), (13, 1), (71359, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_71359 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9498719 : Nat.Prime 9498719 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 9498719 17 [(2, 1), (29, 1), (163771, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_163771 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9822419 : Nat.Prime 9822419 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 9822419 2 [(2, 1), (383, 1), (12823, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_383 (PrimeCertificateTail.factors_prime_cons prime_12823 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9985753 : Nat.Prime 9985753 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 9985753 5 [(2, 3), (3, 2), (7, 1), (19813, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_19813 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10271021 : Nat.Prime 10271021 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 10271021 2 [(2, 2), (5, 1), (19, 1), (151, 1), (179, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_151 (PrimeCertificateTail.factors_prime_cons prime_179 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10349191 : Nat.Prime 10349191 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 10349191 3 [(2, 1), (3, 2), (5, 1), (59, 1), (1949, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_1949 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10568213 : Nat.Prime 10568213 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 10568213 2 [(2, 2), (103, 1), (113, 1), (227, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_103 (PrimeCertificateTail.factors_prime_cons prime_113 (PrimeCertificateTail.factors_prime_cons prime_227 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11015401 : Nat.Prime 11015401 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 11015401 7 [(2, 3), (3, 1), (5, 2), (11, 1), (1669, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_1669 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11378137 : Nat.Prime 11378137 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 11378137 5 [(2, 3), (3, 1), (7, 1), (11, 1), (47, 1), (131, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_131 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12117571 : Nat.Prime 12117571 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 12117571 2 [(2, 1), (3, 1), (5, 1), (71, 1), (5689, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_5689 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12318773 : Nat.Prime 12318773 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 12318773 2 [(2, 2), (1109, 1), (2777, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1109 (PrimeCertificateTail.factors_prime_cons prime_2777 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12641093 : Nat.Prime 12641093 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 12641093 2 [(2, 2), (1483, 1), (2131, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1483 (PrimeCertificateTail.factors_prime_cons prime_2131 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12935431 : Nat.Prime 12935431 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 12935431 3 [(2, 1), (3, 3), (5, 1), (23, 1), (2083, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_2083 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13050497 : Nat.Prime 13050497 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 13050497 3 [(2, 7), (101957, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_101957 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13163221 : Nat.Prime 13163221 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 13163221 10 [(2, 2), (3, 2), (5, 1), (7, 1), (31, 1), (337, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_337 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13615697 : Nat.Prime 13615697 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 13615697 3 [(2, 4), (31, 1), (97, 1), (283, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_97 (PrimeCertificateTail.factors_prime_cons prime_283 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14422619 : Nat.Prime 14422619 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 14422619 2 [(2, 1), (7, 1), (421, 1), (2447, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_421 (PrimeCertificateTail.factors_prime_cons prime_2447 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14585957 : Nat.Prime 14585957 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 14585957 2 [(2, 2), (7, 1), (11, 1), (23, 1), (29, 1), (71, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_71 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15155411 : Nat.Prime 15155411 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 15155411 2 [(2, 1), (5, 1), (1515541, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1515541 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15214447 : Nat.Prime 15214447 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 15214447 5 [(2, 1), (3, 3), (13, 1), (21673, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_21673 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15426991 : Nat.Prime 15426991 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 15426991 6 [(2, 1), (3, 3), (5, 1), (17, 1), (3361, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_3361 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15790321 : Nat.Prime 15790321 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 15790321 19 [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (241, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_241 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15801043 : Nat.Prime 15801043 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 15801043 5 [(2, 1), (3, 1), (83, 1), (31729, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_83 (PrimeCertificateTail.factors_prime_cons prime_31729 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15940853 : Nat.Prime 15940853 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 15940853 2 [(2, 2), (3985213, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3985213 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15966187 : Nat.Prime 15966187 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 24 15966187 3 [(2, 1), (3, 1), (23, 1), (127, 1), (911, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_127 (PrimeCertificateTail.factors_prime_cons prime_911 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17700443 : Nat.Prime 17700443 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 17700443 2 [(2, 1), (31, 1), (71, 1), (4021, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_4021 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17830049 : Nat.Prime 17830049 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 17830049 3 [(2, 5), (53, 1), (10513, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_10513 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19201361 : Nat.Prime 19201361 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 19201361 3 [(2, 4), (5, 1), (240017, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_240017 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19332793 : Nat.Prime 19332793 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 19332793 5 [(2, 3), (3, 2), (29, 1), (47, 1), (197, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_197 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19445659 : Nat.Prime 19445659 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 19445659 3 [(2, 1), (3, 1), (3240943, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_3240943 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_21952477 : Nat.Prime 21952477 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 21952477 2 [(2, 2), (3, 2), (7, 1), (13, 1), (6701, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_6701 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_24352637 : Nat.Prime 24352637 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 24352637 2 [(2, 2), (7, 1), (11, 1), (17, 1), (4651, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_4651 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26167277 : Nat.Prime 26167277 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 26167277 2 [(2, 2), (6541819, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_6541819 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26515103 : Nat.Prime 26515103 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 26515103 5 [(2, 1), (157, 1), (84443, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_157 (PrimeCertificateTail.factors_prime_cons prime_84443 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26674369 : Nat.Prime 26674369 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 26674369 11 [(2, 6), (3, 1), (7, 1), (89, 1), (223, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_89 (PrimeCertificateTail.factors_prime_cons prime_223 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_28336411 : Nat.Prime 28336411 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 28336411 2 [(2, 1), (3, 2), (5, 1), (19, 1), (73, 1), (227, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_227 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_28366831 : Nat.Prime 28366831 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 28366831 3 [(2, 1), (3, 2), (5, 1), (61, 1), (5167, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_61 (PrimeCertificateTail.factors_prime_cons prime_5167 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_28432889 : Nat.Prime 28432889 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 28432889 3 [(2, 3), (11, 1), (323101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_323101 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_28466297 : Nat.Prime 28466297 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 28466297 3 [(2, 3), (17, 1), (209311, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_209311 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_32740751 : Nat.Prime 32740751 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 32740751 7 [(2, 1), (5, 3), (7, 1), (53, 1), (353, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_353 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_33475751 : Nat.Prime 33475751 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 33475751 7 [(2, 1), (5, 3), (7, 1), (11, 1), (37, 1), (47, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_47 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_33529079 : Nat.Prime 33529079 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 25 33529079 19 [(2, 1), (11, 1), (23, 2), (43, 1), (67, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_67 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_33885769 : Nat.Prime 33885769 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 33885769 13 [(2, 3), (3, 1), (7, 1), (201701, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_201701 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_35660099 : Nat.Prime 35660099 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 35660099 2 [(2, 1), (17830049, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17830049 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_35959331 : Nat.Prime 35959331 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 35959331 2 [(2, 1), (5, 1), (11, 1), (326903, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_326903 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_36354389 : Nat.Prime 36354389 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 36354389 2 [(2, 2), (7, 1), (1298371, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_1298371 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_38221823 : Nat.Prime 38221823 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 38221823 5 [(2, 1), (31, 1), (616481, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_616481 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_39888097 : Nat.Prime 39888097 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 39888097 5 [(2, 5), (3, 1), (113, 1), (3677, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_113 (PrimeCertificateTail.factors_prime_cons prime_3677 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_40639147 : Nat.Prime 40639147 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 40639147 5 [(2, 1), (3, 1), (17, 1), (398423, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_398423 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_41419247 : Nat.Prime 41419247 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 41419247 5 [(2, 1), (11, 1), (113, 1), (16661, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_113 (PrimeCertificateTail.factors_prime_cons prime_16661 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_43457149 : Nat.Prime 43457149 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 43457149 2 [(2, 2), (3, 6), (7, 1), (2129, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_2129 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_47392381 : Nat.Prime 47392381 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 47392381 6 [(2, 2), (3, 2), (5, 1), (7, 1), (29, 1), (1297, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_1297 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_47837851 : Nat.Prime 47837851 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 47837851 2 [(2, 1), (3, 1), (5, 2), (318919, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_318919 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_49712413 : Nat.Prime 49712413 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 49712413 2 [(2, 2), (3, 1), (4142701, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_4142701 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_50582341 : Nat.Prime 50582341 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 50582341 7 [(2, 2), (3, 3), (5, 1), (47, 1), (1993, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_1993 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_51918401 : Nat.Prime 51918401 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 51918401 3 [(2, 6), (5, 2), (37, 1), (877, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_877 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_52919333 : Nat.Prime 52919333 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 52919333 2 [(2, 2), (19, 1), (181, 1), (3847, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_181 (PrimeCertificateTail.factors_prime_cons prime_3847 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_53694623 : Nat.Prime 53694623 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 53694623 5 [(2, 1), (37, 1), (725603, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_725603 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_54723593 : Nat.Prime 54723593 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 54723593 3 [(2, 3), (7, 5), (11, 1), (37, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_37 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_56498317 : Nat.Prime 56498317 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 56498317 5 [(2, 2), (3, 1), (7, 1), (461, 1), (1459, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_461 (PrimeCertificateTail.factors_prime_cons prime_1459 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_57432619 : Nat.Prime 57432619 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 57432619 2 [(2, 1), (3, 3), (677, 1), (1571, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_677 (PrimeCertificateTail.factors_prime_cons prime_1571 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_58451857 : Nat.Prime 58451857 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 58451857 5 [(2, 4), (3, 1), (173, 1), (7039, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_173 (PrimeCertificateTail.factors_prime_cons prime_7039 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_59308387 : Nat.Prime 59308387 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 59308387 2 [(2, 1), (3, 1), (19, 1), (41, 1), (12689, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_12689 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_60609719 : Nat.Prime 60609719 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 60609719 7 [(2, 1), (13, 1), (71, 1), (32833, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_32833 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_61713037 : Nat.Prime 61713037 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 61713037 2 [(2, 2), (3, 3), (7, 1), (11, 1), (41, 1), (181, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_181 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_66951503 : Nat.Prime 66951503 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 26 66951503 5 [(2, 1), (33475751, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_33475751 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_74095753 : Nat.Prime 74095753 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 74095753 5 [(2, 3), (3, 1), (3087323, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_3087323 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_74283983 : Nat.Prime 74283983 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 74283983 5 [(2, 1), (17, 2), (128519, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_128519 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_75301021 : Nat.Prime 75301021 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 75301021 6 [(2, 2), (3, 2), (5, 1), (418339, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_418339 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_76483879 : Nat.Prime 76483879 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 76483879 3 [(2, 1), (3, 1), (23, 2), (24097, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_24097 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_77063081 : Nat.Prime 77063081 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 77063081 3 [(2, 3), (5, 1), (47, 1), (179, 1), (229, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_179 (PrimeCertificateTail.factors_prime_cons prime_229 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_77624749 : Nat.Prime 77624749 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 77624749 2 [(2, 2), (3, 2), (137, 1), (15739, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_137 (PrimeCertificateTail.factors_prime_cons prime_15739 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_81351317 : Nat.Prime 81351317 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 81351317 2 [(2, 2), (31, 1), (307, 1), (2137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_307 (PrimeCertificateTail.factors_prime_cons prime_2137 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_83632789 : Nat.Prime 83632789 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 83632789 2 [(2, 2), (3, 2), (191, 1), (12163, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_191 (PrimeCertificateTail.factors_prime_cons prime_12163 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_85952539 : Nat.Prime 85952539 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 85952539 2 [(2, 1), (3, 2), (7, 1), (53, 1), (61, 1), (211, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_61 (PrimeCertificateTail.factors_prime_cons prime_211 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_87033691 : Nat.Prime 87033691 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 87033691 2 [(2, 1), (3, 4), (5, 1), (107449, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_107449 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_91246489 : Nat.Prime 91246489 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 91246489 7 [(2, 3), (3, 1), (3801937, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_3801937 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_93498239 : Nat.Prime 93498239 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 93498239 7 [(2, 1), (61, 1), (79, 1), (89, 1), (109, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_61 (PrimeCertificateTail.factors_prime_cons prime_79 (PrimeCertificateTail.factors_prime_cons prime_89 (PrimeCertificateTail.factors_prime_cons prime_109 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_106675511 : Nat.Prime 106675511 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 106675511 13 [(2, 1), (5, 1), (17, 1), (587, 1), (1069, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_587 (PrimeCertificateTail.factors_prime_cons prime_1069 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_106763873 : Nat.Prime 106763873 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 106763873 3 [(2, 5), (431, 1), (7741, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_431 (PrimeCertificateTail.factors_prime_cons prime_7741 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_109020797 : Nat.Prime 109020797 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 109020797 2 [(2, 2), (17, 1), (37, 1), (43331, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_43331 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_110494051 : Nat.Prime 110494051 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 110494051 2 [(2, 1), (3, 1), (5, 2), (17, 1), (43331, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_43331 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_126510749 : Nat.Prime 126510749 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 126510749 2 [(2, 2), (7, 3), (13, 1), (41, 1), (173, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_173 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_129781363 : Nat.Prime 129781363 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 27 129781363 2 [(2, 1), (3, 1), (19, 1), (1138433, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_1138433 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_138159361 : Nat.Prime 138159361 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 138159361 11 [(2, 8), (3, 2), (5, 1), (67, 1), (179, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_67 (PrimeCertificateTail.factors_prime_cons prime_179 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_138502909 : Nat.Prime 138502909 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 138502909 2 [(2, 2), (3, 2), (3847303, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_3847303 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_138522533 : Nat.Prime 138522533 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 138522533 2 [(2, 2), (313, 1), (110641, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_313 (PrimeCertificateTail.factors_prime_cons prime_110641 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_153654509 : Nat.Prime 153654509 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 153654509 2 [(2, 2), (7, 1), (71, 1), (77291, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_77291 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_157003663 : Nat.Prime 157003663 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 157003663 5 [(2, 1), (3, 1), (26167277, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_26167277 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_158749993 : Nat.Prime 158749993 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 158749993 7 [(2, 3), (3, 2), (131, 1), (16831, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_131 (PrimeCertificateTail.factors_prime_cons prime_16831 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_159257017 : Nat.Prime 159257017 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 159257017 10 [(2, 3), (3, 4), (179, 1), (1373, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_179 (PrimeCertificateTail.factors_prime_cons prime_1373 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_160549733 : Nat.Prime 160549733 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 160549733 2 [(2, 2), (7, 1), (5733919, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_5733919 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_165587057 : Nat.Prime 165587057 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 165587057 3 [(2, 4), (10349191, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_10349191 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_170345671 : Nat.Prime 170345671 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 170345671 13 [(2, 1), (3, 1), (5, 1), (11, 1), (516199, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_516199 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_178871813 : Nat.Prime 178871813 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 178871813 2 [(2, 2), (7, 1), (293, 1), (21803, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_293 (PrimeCertificateTail.factors_prime_cons prime_21803 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_179992321 : Nat.Prime 179992321 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 179992321 7 [(2, 8), (3, 1), (5, 1), (19, 1), (2467, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_2467 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_186956053 : Nat.Prime 186956053 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 186956053 2 [(2, 2), (3, 1), (23, 1), (439, 1), (1543, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_439 (PrimeCertificateTail.factors_prime_cons prime_1543 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_188271829 : Nat.Prime 188271829 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 188271829 6 [(2, 2), (3, 2), (29, 1), (180337, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_180337 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_202301321 : Nat.Prime 202301321 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 202301321 3 [(2, 3), (5, 1), (13, 1), (389041, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_389041 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_202900583 : Nat.Prime 202900583 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 202900583 5 [(2, 1), (19, 1), (1151, 1), (4639, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_1151 (PrimeCertificateTail.factors_prime_cons prime_4639 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_219524771 : Nat.Prime 219524771 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 219524771 6 [(2, 1), (5, 1), (21952477, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_21952477 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_219850753 : Nat.Prime 219850753 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 219850753 7 [(2, 11), (3, 1), (11, 1), (3253, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_3253 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_243016901 : Nat.Prime 243016901 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 243016901 2 [(2, 2), (5, 2), (7, 1), (347167, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_347167 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_243414659 : Nat.Prime 243414659 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 28 243414659 2 [(2, 1), (23, 1), (43, 1), (109, 1), (1129, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_109 (PrimeCertificateTail.factors_prime_cons prime_1129 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_273860047 : Nat.Prime 273860047 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 273860047 6 [(2, 1), (3, 2), (15214447, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_15214447 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_299008537 : Nat.Prime 299008537 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 299008537 10 [(2, 3), (3, 1), (541, 1), (23029, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_541 (PrimeCertificateTail.factors_prime_cons prime_23029 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_317008051 : Nat.Prime 317008051 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 317008051 3 [(2, 1), (3, 1), (5, 2), (1427, 1), (1481, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1427 (PrimeCertificateTail.factors_prime_cons prime_1481 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_320092429 : Nat.Prime 320092429 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 320092429 6 [(2, 2), (3, 1), (26674369, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_26674369 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_341194669 : Nat.Prime 341194669 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 341194669 2 [(2, 2), (3, 1), (28432889, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_28432889 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_341263537 : Nat.Prime 341263537 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 341263537 5 [(2, 4), (3, 1), (1097, 1), (6481, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1097 (PrimeCertificateTail.factors_prime_cons prime_6481 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_356405789 : Nat.Prime 356405789 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 356405789 2 [(2, 2), (281, 1), (317087, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_281 (PrimeCertificateTail.factors_prime_cons prime_317087 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_362474033 : Nat.Prime 362474033 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 362474033 3 [(2, 4), (313, 1), (72379, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_313 (PrimeCertificateTail.factors_prime_cons prime_72379 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_390763741 : Nat.Prime 390763741 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 390763741 2 [(2, 2), (3, 1), (5, 1), (6512729, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_6512729 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_394040687 : Nat.Prime 394040687 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 394040687 5 [(2, 1), (13, 1), (15155411, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_15155411 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_405238079 : Nat.Prime 405238079 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 405238079 7 [(2, 1), (7, 1), (17, 1), (59, 1), (28859, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_28859 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_410262163 : Nat.Prime 410262163 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 410262163 2 [(2, 1), (3, 1), (2579, 1), (26513, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_2579 (PrimeCertificateTail.factors_prime_cons prime_26513 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_473428847 : Nat.Prime 473428847 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 473428847 10 [(2, 1), (11, 1), (83, 1), (259271, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_83 (PrimeCertificateTail.factors_prime_cons prime_259271 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_477136111 : Nat.Prime 477136111 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 477136111 7 [(2, 1), (3, 1), (5, 1), (11, 1), (17, 2), (5003, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_5003 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_491001977 : Nat.Prime 491001977 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 491001977 3 [(2, 3), (23, 1), (1051, 1), (2539, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_1051 (PrimeCertificateTail.factors_prime_cons prime_2539 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_499241387 : Nat.Prime 499241387 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 499241387 2 [(2, 1), (7, 1), (35660099, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_35660099 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_501264979 : Nat.Prime 501264979 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 501264979 2 [(2, 1), (3, 1), (31, 1), (2694973, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_2694973 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_517396487 : Nat.Prime 517396487 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 29 517396487 5 [(2, 1), (19, 1), (13615697, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_13615697 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_549101939 : Nat.Prime 549101939 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 549101939 2 [(2, 1), (7, 2), (11, 1), (17, 1), (19, 2), (83, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_83 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_636689093 : Nat.Prime 636689093 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 636689093 2 [(2, 2), (13, 1), (71, 1), (331, 1), (521, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_331 (PrimeCertificateTail.factors_prime_cons prime_521 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_649593611 : Nat.Prime 649593611 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 649593611 2 [(2, 1), (5, 1), (193, 1), (336577, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_193 (PrimeCertificateTail.factors_prime_cons prime_336577 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_686602771 : Nat.Prime 686602771 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 686602771 3 [(2, 1), (3, 1), (5, 1), (7, 1), (3269537, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_3269537 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_740957531 : Nat.Prime 740957531 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 740957531 2 [(2, 1), (5, 1), (74095753, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_74095753 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_753087317 : Nat.Prime 753087317 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 753087317 2 [(2, 2), (188271829, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_188271829 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_760984361 : Nat.Prime 760984361 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 760984361 3 [(2, 3), (5, 1), (29, 1), (59, 1), (11119, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_11119 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_818831747 : Nat.Prime 818831747 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 818831747 2 [(2, 1), (41, 1), (9985753, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_9985753 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_819602533 : Nat.Prime 819602533 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 819602533 2 [(2, 2), (3, 2), (7, 1), (43, 2), (1759, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_1759 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_856203553 : Nat.Prime 856203553 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 856203553 5 [(2, 5), (3, 2), (53, 1), (56093, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_56093 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_897791393 : Nat.Prime 897791393 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 897791393 3 [(2, 5), (79, 1), (355139, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_79 (PrimeCertificateTail.factors_prime_cons prime_355139 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_917323753 : Nat.Prime 917323753 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 917323753 5 [(2, 3), (3, 1), (38221823, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_38221823 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_965897081 : Nat.Prime 965897081 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 965897081 3 [(2, 3), (5, 1), (937, 1), (25771, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_937 (PrimeCertificateTail.factors_prime_cons prime_25771 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1017926821 : Nat.Prime 1017926821 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 1017926821 10 [(2, 2), (3, 2), (5, 1), (89, 1), (63541, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_89 (PrimeCertificateTail.factors_prime_cons prime_63541 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1042753213 : Nat.Prime 1042753213 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 30 1042753213 2 [(2, 2), (3, 2), (19, 1), (1524493, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_1524493 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1074989753 : Nat.Prime 1074989753 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 1074989753 3 [(2, 3), (19, 1), (419, 1), (16879, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_419 (PrimeCertificateTail.factors_prime_cons prime_16879 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1118765909 : Nat.Prime 1118765909 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 1118765909 3 [(2, 2), (13, 1), (23, 1), (935423, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_935423 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1183295983 : Nat.Prime 1183295983 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 1183295983 6 [(2, 1), (3, 1), (11, 1), (17, 1), (73, 1), (14447, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_14447 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1308697669 : Nat.Prime 1308697669 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 1308697669 2 [(2, 2), (3, 3), (12117571, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_12117571 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1326357793 : Nat.Prime 1326357793 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 1326357793 5 [(2, 5), (3, 2), (4605409, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_4605409 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1341932149 : Nat.Prime 1341932149 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 1341932149 6 [(2, 2), (3, 2), (23, 1), (211, 1), (7681, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_211 (PrimeCertificateTail.factors_prime_cons prime_7681 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1387135459 : Nat.Prime 1387135459 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 1387135459 2 [(2, 1), (3, 2), (77063081, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_77063081 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1484026591 : Nat.Prime 1484026591 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 1484026591 3 [(2, 1), (3, 1), (5, 1), (149, 1), (331997, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_149 (PrimeCertificateTail.factors_prime_cons prime_331997 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1485679661 : Nat.Prime 1485679661 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 1485679661 2 [(2, 2), (5, 1), (74283983, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_74283983 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1923577291 : Nat.Prime 1923577291 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 1923577291 2 [(2, 1), (3, 2), (5, 1), (19, 1), (83, 1), (13553, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_83 (PrimeCertificateTail.factors_prime_cons prime_13553 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1932281371 : Nat.Prime 1932281371 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 1932281371 3 [(2, 1), (3, 2), (5, 1), (17, 1), (1262929, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_1262929 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2022751667 : Nat.Prime 2022751667 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 2022751667 2 [(2, 1), (13, 1), (19, 1), (83, 1), (49333, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_83 (PrimeCertificateTail.factors_prime_cons prime_49333 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2035203641 : Nat.Prime 2035203641 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 31 2035203641 3 [(2, 3), (5, 1), (71, 1), (716621, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_716621 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2503919513 : Nat.Prime 2503919513 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 32 2503919513 3 [(2, 3), (71, 1), (4408309, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_4408309 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2559015863 : Nat.Prime 2559015863 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 32 2559015863 10 [(2, 1), (13, 1), (47, 1), (179, 1), (11699, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_179 (PrimeCertificateTail.factors_prime_cons prime_11699 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2710209871 : Nat.Prime 2710209871 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 32 2710209871 3 [(2, 1), (3, 2), (5, 1), (17, 1), (61, 1), (71, 1), (409, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_61 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_409 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3152163109 : Nat.Prime 3152163109 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 32 3152163109 2 [(2, 2), (3, 1), (173, 1), (1518383, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_173 (PrimeCertificateTail.factors_prime_cons prime_1518383 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3186570557 : Nat.Prime 3186570557 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 32 3186570557 5 [(2, 2), (13, 1), (43, 1), (1425121, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_1425121 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4173176551 : Nat.Prime 4173176551 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 32 4173176551 3 [(2, 1), (3, 1), (5, 2), (107, 1), (260011, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_107 (PrimeCertificateTail.factors_prime_cons prime_260011 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4912990483 : Nat.Prime 4912990483 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 4912990483 3 [(2, 1), (3, 1), (818831747, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_818831747 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5203536083 : Nat.Prime 5203536083 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 5203536083 5 [(2, 1), (281, 1), (9258961, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_281 (PrimeCertificateTail.factors_prime_cons prime_9258961 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5232303991 : Nat.Prime 5232303991 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 5232303991 3 [(2, 1), (3, 2), (5, 1), (101, 1), (575611, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_101 (PrimeCertificateTail.factors_prime_cons prime_575611 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5279081161 : Nat.Prime 5279081161 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 5279081161 22 [(2, 3), (3, 1), (5, 1), (173, 1), (254291, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_173 (PrimeCertificateTail.factors_prime_cons prime_254291 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5313349469 : Nat.Prime 5313349469 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 5313349469 2 [(2, 2), (7, 1), (19, 1), (71, 1), (163, 1), (863, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_163 (PrimeCertificateTail.factors_prime_cons prime_863 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5619560351 : Nat.Prime 5619560351 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 5619560351 11 [(2, 1), (5, 2), (43, 1), (601, 1), (4349, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_601 (PrimeCertificateTail.factors_prime_cons prime_4349 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6229705073 : Nat.Prime 6229705073 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 6229705073 3 [(2, 4), (709, 1), (549163, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_709 (PrimeCertificateTail.factors_prime_cons prime_549163 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6396985603 : Nat.Prime 6396985603 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 6396985603 3 [(2, 1), (3, 2), (7, 1), (1663, 1), (30529, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_1663 (PrimeCertificateTail.factors_prime_cons prime_30529 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6591126331 : Nat.Prime 6591126331 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 6591126331 2 [(2, 1), (3, 4), (5, 1), (23, 1), (499, 1), (709, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_499 (PrimeCertificateTail.factors_prime_cons prime_709 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6926057423 : Nat.Prime 6926057423 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 6926057423 5 [(2, 1), (19, 1), (173, 1), (601, 1), (1753, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_173 (PrimeCertificateTail.factors_prime_cons prime_601 (PrimeCertificateTail.factors_prime_cons prime_1753 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6955024969 : Nat.Prime 6955024969 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 6955024969 11 [(2, 3), (3, 2), (151, 1), (639719, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_151 (PrimeCertificateTail.factors_prime_cons prime_639719 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7027573627 : Nat.Prime 7027573627 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 7027573627 2 [(2, 1), (3, 2), (271, 1), (359, 1), (4013, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_271 (PrimeCertificateTail.factors_prime_cons prime_359 (PrimeCertificateTail.factors_prime_cons prime_4013 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7280837009 : Nat.Prime 7280837009 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 7280837009 3 [(2, 4), (487, 1), (934399, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_487 (PrimeCertificateTail.factors_prime_cons prime_934399 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7380301351 : Nat.Prime 7380301351 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 7380301351 12 [(2, 1), (3, 1), (5, 2), (29, 1), (41, 1), (41381, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_41381 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7687427147 : Nat.Prime 7687427147 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 7687427147 2 [(2, 1), (7, 1), (549101939, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_549101939 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7941336391 : Nat.Prime 7941336391 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 33 7941336391 7 [(2, 1), (3, 4), (5, 1), (13, 1), (73, 1), (10331, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_10331 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8777641277 : Nat.Prime 8777641277 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 34 8777641277 2 [(2, 2), (37, 1), (59308387, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_59308387 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8813737453 : Nat.Prime 8813737453 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 34 8813737453 6 [(2, 2), (3, 1), (13, 1), (56498317, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_56498317 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9093032813 : Nat.Prime 9093032813 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 34 9093032813 2 [(2, 2), (89, 1), (2027, 1), (12601, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_89 (PrimeCertificateTail.factors_prime_cons prime_2027 (PrimeCertificateTail.factors_prime_cons prime_12601 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10818404171 : Nat.Prime 10818404171 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 34 10818404171 2 [(2, 1), (5, 1), (7, 1), (113, 1), (1367687, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_113 (PrimeCertificateTail.factors_prime_cons prime_1367687 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10901382599 : Nat.Prime 10901382599 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 34 10901382599 7 [(2, 1), (103, 1), (52919333, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_103 (PrimeCertificateTail.factors_prime_cons prime_52919333 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10985644337 : Nat.Prime 10985644337 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 34 10985644337 3 [(2, 4), (686602771, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_686602771 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11494631221 : Nat.Prime 11494631221 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 34 11494631221 2 [(2, 2), (3, 1), (5, 1), (67, 1), (107, 1), (26723, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_67 (PrimeCertificateTail.factors_prime_cons prime_107 (PrimeCertificateTail.factors_prime_cons prime_26723 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12183418997 : Nat.Prime 12183418997 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 34 12183418997 2 [(2, 2), (7, 3), (31, 1), (286453, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_286453 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13248149407 : Nat.Prime 13248149407 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 34 13248149407 3 [(2, 1), (3, 1), (2243, 1), (984407, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_2243 (PrimeCertificateTail.factors_prime_cons prime_984407 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14807473717 : Nat.Prime 14807473717 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 34 14807473717 2 [(2, 2), (3, 1), (7, 1), (281, 1), (627329, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_281 (PrimeCertificateTail.factors_prime_cons prime_627329 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15023517079 : Nat.Prime 15023517079 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 34 15023517079 3 [(2, 1), (3, 1), (2503919513, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_2503919513 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_18025346837 : Nat.Prime 18025346837 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 35 18025346837 2 [(2, 2), (7, 1), (23, 1), (29, 1), (965161, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_965161 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_18319961993 : Nat.Prime 18319961993 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 35 18319961993 3 [(2, 3), (157, 1), (14585957, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_157 (PrimeCertificateTail.factors_prime_cons prime_14585957 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_18393074831 : Nat.Prime 18393074831 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 35 18393074831 19 [(2, 1), (5, 1), (13, 1), (19, 1), (7446589, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_7446589 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19178633189 : Nat.Prime 19178633189 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 35 19178633189 3 [(2, 2), (11, 1), (13, 1), (33529079, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_33529079 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_22452963493 : Nat.Prime 22452963493 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 35 22452963493 2 [(2, 2), (3, 1), (23, 1), (81351317, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_81351317 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_22744391569 : Nat.Prime 22744391569 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 35 22744391569 34 [(2, 4), (3, 1), (941, 1), (503551, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_941 (PrimeCertificateTail.factors_prime_cons prime_503551 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_22846550677 : Nat.Prime 22846550677 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 35 22846550677 5 [(2, 2), (3, 1), (43, 1), (79, 1), (560459, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_79 (PrimeCertificateTail.factors_prime_cons prime_560459 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23694617333 : Nat.Prime 23694617333 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 35 23694617333 2 [(2, 2), (3191, 1), (1856363, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3191 (PrimeCertificateTail.factors_prime_cons prime_1856363 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_25694716037 : Nat.Prime 25694716037 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 35 25694716037 2 [(2, 2), (11, 1), (83, 1), (1471, 1), (4783, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_83 (PrimeCertificateTail.factors_prime_cons prime_1471 (PrimeCertificateTail.factors_prime_cons prime_4783 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_32615261429 : Nat.Prime 32615261429 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 35 32615261429 2 [(2, 2), (149, 1), (54723593, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_149 (PrimeCertificateTail.factors_prime_cons prime_54723593 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_40232063423 : Nat.Prime 40232063423 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 36 40232063423 5 [(2, 1), (17, 1), (1183295983, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_1183295983 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_51315066071 : Nat.Prime 51315066071 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 36 51315066071 17 [(2, 1), (5, 1), (13037, 1), (393611, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13037 (PrimeCertificateTail.factors_prime_cons prime_393611 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_58144507639 : Nat.Prime 58144507639 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 36 58144507639 6 [(2, 1), (3, 1), (7, 1), (29, 1), (389, 1), (122719, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_389 (PrimeCertificateTail.factors_prime_cons prime_122719 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_65442291787 : Nat.Prime 65442291787 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 36 65442291787 2 [(2, 1), (3, 2), (39233, 1), (92669, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_39233 (PrimeCertificateTail.factors_prime_cons prime_92669 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_65911365493 : Nat.Prime 65911365493 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 36 65911365493 2 [(2, 2), (3, 1), (7, 2), (59, 1), (1899901, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_1899901 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_66915574937 : Nat.Prime 66915574937 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 36 66915574937 3 [(2, 3), (7, 1), (97, 1), (12318773, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_97 (PrimeCertificateTail.factors_prime_cons prime_12318773 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_74459571089 : Nat.Prime 74459571089 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 37 74459571089 3 [(2, 4), (7, 1), (23, 1), (31, 1), (157, 1), (5939, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_157 (PrimeCertificateTail.factors_prime_cons prime_5939 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_86736873851 : Nat.Prime 86736873851 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 37 86736873851 2 [(2, 1), (5, 2), (11, 1), (17, 1), (9276671, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_9276671 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_97097032471 : Nat.Prime 97097032471 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 37 97097032471 6 [(2, 1), (3, 1), (5, 1), (19, 1), (170345671, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_170345671 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_101032308749 : Nat.Prime 101032308749 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 37 101032308749 2 [(2, 2), (7, 3), (23, 1), (1109, 1), (2887, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_1109 (PrimeCertificateTail.factors_prime_cons prime_2887 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_102903831227 : Nat.Prime 102903831227 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 37 102903831227 2 [(2, 1), (7, 1), (67, 1), (151, 1), (726527, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_67 (PrimeCertificateTail.factors_prime_cons prime_151 (PrimeCertificateTail.factors_prime_cons prime_726527 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_110358448987 : Nat.Prime 110358448987 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 37 110358448987 2 [(2, 1), (3, 1), (18393074831, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_18393074831 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_147648715897 : Nat.Prime 147648715897 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 38 147648715897 10 [(2, 3), (3, 1), (11, 1), (251, 1), (2228189, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_251 (PrimeCertificateTail.factors_prime_cons prime_2228189 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_154519433207 : Nat.Prime 154519433207 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 38 154519433207 5 [(2, 1), (181, 1), (263, 1), (1117, 1), (1453, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_181 (PrimeCertificateTail.factors_prime_cons prime_263 (PrimeCertificateTail.factors_prime_cons prime_1117 (PrimeCertificateTail.factors_prime_cons prime_1453 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_156533736137 : Nat.Prime 156533736137 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 38 156533736137 3 [(2, 3), (89, 1), (219850753, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_89 (PrimeCertificateTail.factors_prime_cons prime_219850753 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_175116412321 : Nat.Prime 175116412321 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 38 175116412321 23 [(2, 5), (3, 1), (5, 1), (19, 1), (19201361, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_19201361 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_186247515539 : Nat.Prime 186247515539 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 38 186247515539 2 [(2, 1), (7, 1), (29, 1), (9791, 1), (46853, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_9791 (PrimeCertificateTail.factors_prime_cons prime_46853 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_219243175247 : Nat.Prime 219243175247 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 38 219243175247 5 [(2, 1), (48647, 1), (2253409, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_48647 (PrimeCertificateTail.factors_prime_cons prime_2253409 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_228218673203 : Nat.Prime 228218673203 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 38 228218673203 2 [(2, 1), (13, 1), (8777641277, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_8777641277 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_235806221219 : Nat.Prime 235806221219 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 38 235806221219 2 [(2, 1), (37, 1), (3186570557, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_3186570557 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_319569932611 : Nat.Prime 319569932611 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 39 319569932611 3 [(2, 1), (3, 4), (5, 1), (17, 1), (53, 1), (437881, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_437881 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_364041850451 : Nat.Prime 364041850451 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 39 364041850451 2 [(2, 1), (5, 2), (7280837009, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7280837009 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_372495031079 : Nat.Prime 372495031079 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 39 372495031079 13 [(2, 1), (186247515539, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_186247515539 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_382949770837 : Nat.Prime 382949770837 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 39 382949770837 5 [(2, 2), (3, 1), (17, 1), (6247, 1), (300497, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_6247 (PrimeCertificateTail.factors_prime_cons prime_300497 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_439679087833 : Nat.Prime 439679087833 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 39 439679087833 5 [(2, 3), (3, 1), (18319961993, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_18319961993 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_442805916961 : Nat.Prime 442805916961 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 39 442805916961 23 [(2, 5), (3, 2), (5, 1), (11, 1), (17, 1), (479, 1), (3433, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_479 (PrimeCertificateTail.factors_prime_cons prime_3433 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_550716914399 : Nat.Prime 550716914399 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 40 550716914399 7 [(2, 1), (7, 2), (5619560351, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_5619560351 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_630982306189 : Nat.Prime 630982306189 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 40 630982306189 2 [(2, 2), (3, 3), (13, 1), (19441, 1), (23117, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_19441 (PrimeCertificateTail.factors_prime_cons prime_23117 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_712414468873 : Nat.Prime 712414468873 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 40 712414468873 5 [(2, 3), (3, 2), (29, 1), (341194669, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_341194669 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_800610467101 : Nat.Prime 800610467101 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 40 800610467101 2 [(2, 2), (3, 1), (5, 2), (31, 1), (659, 1), (130633, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_659 (PrimeCertificateTail.factors_prime_cons prime_130633 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_881815031927 : Nat.Prime 881815031927 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 40 881815031927 5 [(2, 1), (29, 1), (79, 1), (6569, 1), (29297, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_79 (PrimeCertificateTail.factors_prime_cons prime_6569 (PrimeCertificateTail.factors_prime_cons prime_29297 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1142832022291 : Nat.Prime 1142832022291 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 41 1142832022291 12 [(2, 1), (3, 2), (5, 1), (7, 1), (139, 1), (13050497, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_139 (PrimeCertificateTail.factors_prime_cons prime_13050497 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1202737455611 : Nat.Prime 1202737455611 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 41 1202737455611 2 [(2, 1), (5, 1), (47, 1), (2559015863, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_2559015863 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1448477243063 : Nat.Prime 1448477243063 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 41 1448477243063 5 [(2, 1), (47, 1), (181, 1), (5279, 1), (16127, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_181 (PrimeCertificateTail.factors_prime_cons prime_5279 (PrimeCertificateTail.factors_prime_cons prime_16127 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1616837937719 : Nat.Prime 1616837937719 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 41 1616837937719 7 [(2, 1), (103, 1), (1979, 1), (3966007, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_103 (PrimeCertificateTail.factors_prime_cons prime_1979 (PrimeCertificateTail.factors_prime_cons prime_3966007 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1753945401977 : Nat.Prime 1753945401977 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 41 1753945401977 3 [(2, 3), (219243175247, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_219243175247 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1989488454449 : Nat.Prime 1989488454449 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 41 1989488454449 6 [(2, 4), (11, 1), (47, 1), (1039, 1), (231481, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_1039 (PrimeCertificateTail.factors_prime_cons prime_231481 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2001040872539 : Nat.Prime 2001040872539 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 41 2001040872539 2 [(2, 1), (17117, 1), (58451857, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17117 (PrimeCertificateTail.factors_prime_cons prime_58451857 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2361339617501 : Nat.Prime 2361339617501 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 42 2361339617501 2 [(2, 2), (5, 4), (19, 1), (49712413, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_49712413 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2422045222879 : Nat.Prime 2422045222879 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 42 2422045222879 3 [(2, 1), (3, 1), (19, 1), (199, 1), (106763873, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_199 (PrimeCertificateTail.factors_prime_cons prime_106763873 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2724194600947 : Nat.Prime 2724194600947 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 42 2724194600947 3 [(2, 1), (3, 2), (7, 1), (13, 1), (211, 1), (7882097, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_211 (PrimeCertificateTail.factors_prime_cons prime_7882097 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2829674654629 : Nat.Prime 2829674654629 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 42 2829674654629 6 [(2, 2), (3, 1), (235806221219, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_235806221219 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3069794328197 : Nat.Prime 3069794328197 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 42 3069794328197 2 [(2, 2), (43, 1), (44621, 1), (399983, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_44621 (PrimeCertificateTail.factors_prime_cons prime_399983 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3271389001471 : Nat.Prime 3271389001471 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 42 3271389001471 12 [(2, 1), (3, 3), (5, 1), (347, 1), (4969, 1), (7027, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_347 (PrimeCertificateTail.factors_prime_cons prime_4969 (PrimeCertificateTail.factors_prime_cons prime_7027 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3283588482143 : Nat.Prime 3283588482143 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 42 3283588482143 5 [(2, 1), (311, 1), (5279081161, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_311 (PrimeCertificateTail.factors_prime_cons prime_5279081161 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4773167084981 : Nat.Prime 4773167084981 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 43 4773167084981 2 [(2, 2), (5, 1), (7, 1), (15083, 1), (2260429, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_15083 (PrimeCertificateTail.factors_prime_cons prime_2260429 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5957401160339 : Nat.Prime 5957401160339 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 43 5957401160339 2 [(2, 1), (4549, 1), (21023, 1), (31147, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_4549 (PrimeCertificateTail.factors_prime_cons prime_21023 (PrimeCertificateTail.factors_prime_cons prime_31147 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6312138123719 : Nat.Prime 6312138123719 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 43 6312138123719 7 [(2, 1), (7, 2), (6271, 1), (10271021, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_6271 (PrimeCertificateTail.factors_prime_cons prime_10271021 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_6749672148391 : Nat.Prime 6749672148391 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 43 6749672148391 3 [(2, 1), (3, 1), (5, 1), (43, 1), (5232303991, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_5232303991 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7461442337171 : Nat.Prime 7461442337171 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 43 7461442337171 2 [(2, 1), (5, 1), (19, 1), (53, 1), (740957531, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_740957531 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8893922292841 : Nat.Prime 8893922292841 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 44 8893922292841 19 [(2, 3), (3, 1), (5, 1), (13, 1), (58199, 1), (97961, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_58199 (PrimeCertificateTail.factors_prime_cons prime_97961 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8910010011913 : Nat.Prime 8910010011913 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 44 8910010011913 5 [(2, 3), (3, 1), (193, 1), (1923577291, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_193 (PrimeCertificateTail.factors_prime_cons prime_1923577291 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8980729609793 : Nat.Prime 8980729609793 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 44 8980729609793 3 [(2, 6), (164581, 1), (852613, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_164581 (PrimeCertificateTail.factors_prime_cons prime_852613 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9546334169963 : Nat.Prime 9546334169963 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 44 9546334169963 2 [(2, 1), (4773167084981, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_4773167084981 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9917690476217 : Nat.Prime 9917690476217 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 44 9917690476217 3 [(2, 3), (199, 1), (6229705073, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_199 (PrimeCertificateTail.factors_prime_cons prime_6229705073 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13946823316397 : Nat.Prime 13946823316397 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 44 13946823316397 2 [(2, 2), (23, 2), (6591126331, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_6591126331 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15616676048269 : Nat.Prime 15616676048269 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 44 15616676048269 2 [(2, 2), (3, 1), (73523, 1), (17700443, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_73523 (PrimeCertificateTail.factors_prime_cons prime_17700443 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19353333925433 : Nat.Prime 19353333925433 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 45 19353333925433 3 [(2, 3), (13, 1), (379, 1), (491001977, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_379 (PrimeCertificateTail.factors_prime_cons prime_491001977 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_22080463936733 : Nat.Prime 22080463936733 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 45 22080463936733 2 [(2, 2), (14009, 1), (394040687, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_14009 (PrimeCertificateTail.factors_prime_cons prime_394040687 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23030678453093 : Nat.Prime 23030678453093 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 45 23030678453093 2 [(2, 2), (236429, 1), (24352637, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_236429 (PrimeCertificateTail.factors_prime_cons prime_24352637 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23272548489347 : Nat.Prime 23272548489347 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 45 23272548489347 2 [(2, 1), (13, 1), (997, 1), (897791393, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_997 (PrimeCertificateTail.factors_prime_cons prime_897791393 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23887092040003 : Nat.Prime 23887092040003 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 45 23887092040003 2 [(2, 1), (3, 2), (421, 1), (3152163109, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_421 (PrimeCertificateTail.factors_prime_cons prime_3152163109 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23940200041837 : Nat.Prime 23940200041837 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 45 23940200041837 2 [(2, 2), (3, 1), (13, 1), (59, 1), (1297, 1), (2005447, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_1297 (PrimeCertificateTail.factors_prime_cons prime_2005447 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_24596037983249 : Nat.Prime 24596037983249 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 45 24596037983249 3 [(2, 4), (4241, 1), (362474033, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_4241 (PrimeCertificateTail.factors_prime_cons prime_362474033 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_27106040623997 : Nat.Prime 27106040623997 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 45 27106040623997 2 [(2, 2), (30869, 1), (219524771, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_30869 (PrimeCertificateTail.factors_prime_cons prime_219524771 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_36128016706489 : Nat.Prime 36128016706489 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 46 36128016706489 19 [(2, 3), (3, 1), (7, 1), (1657, 1), (129781363, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_1657 (PrimeCertificateTail.factors_prime_cons prime_129781363 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_37154559389503 : Nat.Prime 37154559389503 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 46 37154559389503 3 [(2, 1), (3, 1), (241, 1), (25694716037, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_241 (PrimeCertificateTail.factors_prime_cons prime_25694716037 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_38108046529237 : Nat.Prime 38108046529237 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 46 38108046529237 5 [(2, 2), (3, 1), (139, 1), (22846550677, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_139 (PrimeCertificateTail.factors_prime_cons prime_22846550677 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_42647363565133 : Nat.Prime 42647363565133 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 46 42647363565133 5 [(2, 2), (3, 1), (23, 1), (154519433207, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_154519433207 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_44160927873467 : Nat.Prime 44160927873467 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 46 44160927873467 2 [(2, 1), (22080463936733, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_22080463936733 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_49730905521971 : Nat.Prime 49730905521971 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 46 49730905521971 2 [(2, 1), (5, 1), (41, 1), (4261, 1), (28466297, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_4261 (PrimeCertificateTail.factors_prime_cons prime_28466297 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_50497104989753 : Nat.Prime 50497104989753 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 46 50497104989753 3 [(2, 3), (6312138123719, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_6312138123719 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_53634802387081 : Nat.Prime 53634802387081 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 46 53634802387081 7 [(2, 3), (3, 1), (5, 1), (41, 1), (10901382599, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_10901382599 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_57134901376297 : Nat.Prime 57134901376297 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 46 57134901376297 7 [(2, 3), (3, 2), (196657, 1), (4035149, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_196657 (PrimeCertificateTail.factors_prime_cons prime_4035149 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_62466704193077 : Nat.Prime 62466704193077 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 46 62466704193077 2 [(2, 2), (15616676048269, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_15616676048269 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_104188055880421 : Nat.Prime 104188055880421 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 47 104188055880421 10 [(2, 2), (3, 4), (5, 1), (769, 1), (83632789, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_769 (PrimeCertificateTail.factors_prime_cons prime_83632789 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_126373424376211 : Nat.Prime 126373424376211 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 47 126373424376211 2 [(2, 1), (3, 1), (5, 1), (11, 1), (382949770837, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_382949770837 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_134048014735363 : Nat.Prime 134048014735363 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 47 134048014735363 2 [(2, 1), (3, 1), (7, 1), (13, 1), (1777, 1), (138159361, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_1777 (PrimeCertificateTail.factors_prime_cons prime_138159361 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_147350127753457 : Nat.Prime 147350127753457 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 147350127753457 5 [(2, 4), (3, 1), (3069794328197, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_3069794328197 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_152451167920523 : Nat.Prime 152451167920523 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 152451167920523 2 [(2, 1), (3217, 1), (23694617333, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3217 (PrimeCertificateTail.factors_prime_cons prime_23694617333 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_184349833435309 : Nat.Prime 184349833435309 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 184349833435309 7 [(2, 2), (3, 1), (37, 1), (12253, 1), (33885769, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_12253 (PrimeCertificateTail.factors_prime_cons prime_33885769 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_190984907471459 : Nat.Prime 190984907471459 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 190984907471459 2 [(2, 1), (4253, 1), (22452963493, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_4253 (PrimeCertificateTail.factors_prime_cons prime_22452963493 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_194126517901411 : Nat.Prime 194126517901411 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 194126517901411 3 [(2, 1), (3, 1), (5, 1), (61, 1), (35837, 1), (2960071, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_61 (PrimeCertificateTail.factors_prime_cons prime_35837 (PrimeCertificateTail.factors_prime_cons prime_2960071 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_222446571052529 : Nat.Prime 222446571052529 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 222446571052529 3 [(2, 4), (1013, 1), (1061, 1), (12935431, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1013 (PrimeCertificateTail.factors_prime_cons prime_1061 (PrimeCertificateTail.factors_prime_cons prime_12935431 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_229515868181137 : Nat.Prime 229515868181137 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 229515868181137 5 [(2, 4), (3, 1), (2789, 1), (23909, 1), (71707, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_2789 (PrimeCertificateTail.factors_prime_cons prime_23909 (PrimeCertificateTail.factors_prime_cons prime_71707 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_231401439823007 : Nat.Prime 231401439823007 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 231401439823007 5 [(2, 1), (5087, 1), (22744391569, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5087 (PrimeCertificateTail.factors_prime_cons prime_22744391569 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_236361033598597 : Nat.Prime 236361033598597 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 236361033598597 2 [(2, 2), (3, 1), (2003, 1), (60251, 1), (163211, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_2003 (PrimeCertificateTail.factors_prime_cons prime_60251 (PrimeCertificateTail.factors_prime_cons prime_163211 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_244896039491431 : Nat.Prime 244896039491431 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 244896039491431 3 [(2, 1), (3, 1), (5, 1), (521, 1), (2161, 1), (7250501, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_521 (PrimeCertificateTail.factors_prime_cons prime_2161 (PrimeCertificateTail.factors_prime_cons prime_7250501 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_256713439910351 : Nat.Prime 256713439910351 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 256713439910351 7 [(2, 1), (5, 2), (89, 1), (617, 1), (93498239, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_89 (PrimeCertificateTail.factors_prime_cons prime_617 (PrimeCertificateTail.factors_prime_cons prime_93498239 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_258727837706153 : Nat.Prime 258727837706153 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 258727837706153 3 [(2, 3), (21017, 1), (26627, 1), (57791, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_21017 (PrimeCertificateTail.factors_prime_cons prime_26627 (PrimeCertificateTail.factors_prime_cons prime_57791 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_274213858833569 : Nat.Prime 274213858833569 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 274213858833569 3 [(2, 5), (23, 1), (127, 1), (5581, 1), (525649, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_127 (PrimeCertificateTail.factors_prime_cons prime_5581 (PrimeCertificateTail.factors_prime_cons prime_525649 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_278025841371571 : Nat.Prime 278025841371571 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 48 278025841371571 2 [(2, 1), (3, 1), (5, 1), (29, 1), (319569932611, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_319569932611 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_282967465462901 : Nat.Prime 282967465462901 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 49 282967465462901 2 [(2, 2), (5, 2), (2829674654629, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_2829674654629 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_286899007194209 : Nat.Prime 286899007194209 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 49 286899007194209 3 [(2, 5), (137, 1), (65442291787, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_137 (PrimeCertificateTail.factors_prime_cons prime_65442291787 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_731241308366977 : Nat.Prime 731241308366977 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 50 731241308366977 5 [(2, 7), (3, 1), (11, 1), (138289, 1), (1251841, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_138289 (PrimeCertificateTail.factors_prime_cons prime_1251841 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_867072400955737 : Nat.Prime 867072400955737 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 50 867072400955737 5 [(2, 3), (3, 1), (36128016706489, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_36128016706489 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1219073829385631 : Nat.Prime 1219073829385631 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 51 1219073829385631 7 [(2, 1), (5, 1), (602603, 1), (202301321, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_602603 (PrimeCertificateTail.factors_prime_cons prime_202301321 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1283402011260217 : Nat.Prime 1283402011260217 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 51 1283402011260217 5 [(2, 3), (3, 1), (5059993, 1), (10568213, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5059993 (PrimeCertificateTail.factors_prime_cons prime_10568213 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1355090948701307 : Nat.Prime 1355090948701307 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 51 1355090948701307 2 [(2, 1), (23, 1), (67, 1), (439679087833, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_67 (PrimeCertificateTail.factors_prime_cons prime_439679087833 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1358478460054883 : Nat.Prime 1358478460054883 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 51 1358478460054883 2 [(2, 1), (19, 1), (31, 1), (59, 1), (1237, 1), (15801043, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_1237 (PrimeCertificateTail.factors_prime_cons prime_15801043 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2487614799533467 : Nat.Prime 2487614799533467 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 52 2487614799533467 2 [(2, 1), (3, 1), (17, 1), (107, 1), (719, 1), (317008051, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_107 (PrimeCertificateTail.factors_prime_cons prime_719 (PrimeCertificateTail.factors_prime_cons prime_317008051 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2578191702378223 : Nat.Prime 2578191702378223 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 52 2578191702378223 31 [(2, 1), (3, 1), (7, 1), (757, 1), (17449, 1), (4647287, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_757 (PrimeCertificateTail.factors_prime_cons prime_17449 (PrimeCertificateTail.factors_prime_cons prime_4647287 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2949056324177987 : Nat.Prime 2949056324177987 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 52 2949056324177987 2 [(2, 1), (11, 1), (134048014735363, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_134048014735363 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4442999119440559 : Nat.Prime 4442999119440559 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 52 4442999119440559 3 [(2, 1), (3, 1), (31, 1), (23887092040003, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_23887092040003 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4581245714503187 : Nat.Prime 4581245714503187 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 53 4581245714503187 2 [(2, 1), (43, 1), (89, 1), (142787, 1), (4191857, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_89 (PrimeCertificateTail.factors_prime_cons prime_142787 (PrimeCertificateTail.factors_prime_cons prime_4191857 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4968099310706717 : Nat.Prime 4968099310706717 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 53 4968099310706717 2 [(2, 2), (41, 1), (521, 1), (58144507639, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_521 (PrimeCertificateTail.factors_prime_cons prime_58144507639 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5868639165502499 : Nat.Prime 5868639165502499 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 53 5868639165502499 2 [(2, 1), (7, 1), (11, 1), (38108046529237, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_38108046529237 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5954789541874429 : Nat.Prime 5954789541874429 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 53 5954789541874429 2 [(2, 2), (3, 3), (71, 1), (907, 1), (856203553, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_907 (PrimeCertificateTail.factors_prime_cons prime_856203553 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7513239112629253 : Nat.Prime 7513239112629253 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 53 7513239112629253 2 [(2, 2), (3, 1), (41, 1), (294131, 1), (51918401, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_294131 (PrimeCertificateTail.factors_prime_cons prime_51918401 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11699860933871633 : Nat.Prime 11699860933871633 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 54 11699860933871633 3 [(2, 4), (731241308366977, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_731241308366977 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12242277911876227 : Nat.Prime 12242277911876227 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 54 12242277911876227 3 [(2, 1), (3, 1), (311, 1), (4889, 1), (1341932149, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_311 (PrimeCertificateTail.factors_prime_cons prime_4889 (PrimeCertificateTail.factors_prime_cons prime_1341932149 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12986708055155473 : Nat.Prime 12986708055155473 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 54 12986708055155473 10 [(2, 4), (3, 1), (11, 1), (24596037983249, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_24596037983249 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13098217061559923 : Nat.Prime 13098217061559923 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 54 13098217061559923 2 [(2, 1), (31, 1), (2053, 1), (102903831227, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_2053 (PrimeCertificateTail.factors_prime_cons prime_102903831227 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14135668405814183 : Nat.Prime 14135668405814183 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 54 14135668405814183 5 [(2, 1), (787, 1), (8980729609793, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_787 (PrimeCertificateTail.factors_prime_cons prime_8980729609793 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14684240648681029 : Nat.Prime 14684240648681029 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 54 14684240648681029 2 [(2, 2), (3, 3), (19, 1), (397, 1), (18025346837, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_397 (PrimeCertificateTail.factors_prime_cons prime_18025346837 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17869491975785327 : Nat.Prime 17869491975785327 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 54 17869491975785327 5 [(2, 1), (1721, 1), (10357, 1), (501264979, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1721 (PrimeCertificateTail.factors_prime_cons prime_10357 (PrimeCertificateTail.factors_prime_cons prime_501264979 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_22059150528732809 : Nat.Prime 22059150528732809 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 55 22059150528732809 3 [(2, 3), (29, 1), (126257, 1), (753087317, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_126257 (PrimeCertificateTail.factors_prime_cons prime_753087317 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_24489603949143101 : Nat.Prime 24489603949143101 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 55 24489603949143101 2 [(2, 2), (5, 2), (244896039491431, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_244896039491431 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_29457403856038493 : Nat.Prime 29457403856038493 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 55 29457403856038493 2 [(2, 2), (29, 1), (191459, 1), (1326357793, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_191459 (PrimeCertificateTail.factors_prime_cons prime_1326357793 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_34935511127059061 : Nat.Prime 34935511127059061 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 55 34935511127059061 3 [(2, 2), (5, 1), (7, 2), (1093, 1), (32615261429, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_1093 (PrimeCertificateTail.factors_prime_cons prime_32615261429 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_47180102841917011 : Nat.Prime 47180102841917011 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 56 47180102841917011 10 [(2, 1), (3, 2), (5, 1), (7, 1), (43, 1), (9133, 1), (9973, 1), (19121, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_9133 (PrimeCertificateTail.factors_prime_cons prime_9973 (PrimeCertificateTail.factors_prime_cons prime_19121 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_54294344049046663 : Nat.Prime 54294344049046663 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 56 54294344049046663 3 [(2, 1), (3, 2), (11, 1), (274213858833569, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_274213858833569 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_100083405736572691 : Nat.Prime 100083405736572691 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 57 100083405736572691 10 [(2, 1), (3, 1), (5, 1), (3103391, 1), (1074989753, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_3103391 (PrimeCertificateTail.factors_prime_cons prime_1074989753 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_100713657168883147 : Nat.Prime 100713657168883147 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 57 100713657168883147 2 [(2, 1), (3, 1), (167, 1), (18917, 1), (5313349469, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_167 (PrimeCertificateTail.factors_prime_cons prime_18917 (PrimeCertificateTail.factors_prime_cons prime_5313349469 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_153698588941734073 : Nat.Prime 153698588941734073 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 58 153698588941734073 7 [(2, 3), (3, 6), (1237, 1), (69739, 1), (305497, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1237 (PrimeCertificateTail.factors_prime_cons prime_69739 (PrimeCertificateTail.factors_prime_cons prime_305497 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_231770608636670291 : Nat.Prime 231770608636670291 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 58 231770608636670291 10 [(2, 1), (5, 1), (11, 1), (47, 1), (140053, 1), (320092429, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_140053 (PrimeCertificateTail.factors_prime_cons prime_320092429 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_295062233360608367 : Nat.Prime 295062233360608367 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 59 295062233360608367 5 [(2, 1), (37, 1), (479, 1), (1459, 1), (2473, 1), (2307103, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_479 (PrimeCertificateTail.factors_prime_cons prime_1459 (PrimeCertificateTail.factors_prime_cons prime_2473 (PrimeCertificateTail.factors_prime_cons prime_2307103 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_402854628675532589 : Nat.Prime 402854628675532589 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 59 402854628675532589 2 [(2, 2), (100713657168883147, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_100713657168883147 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_425737246857625907 : Nat.Prime 425737246857625907 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 59 425737246857625907 2 [(2, 1), (7, 1), (751, 1), (30941, 1), (1308697669, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_751 (PrimeCertificateTail.factors_prime_cons prime_30941 (PrimeCertificateTail.factors_prime_cons prime_1308697669 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_488397607547903117 : Nat.Prime 488397607547903117 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 59 488397607547903117 2 [(2, 2), (7, 1), (409, 1), (42647363565133, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_409 (PrimeCertificateTail.factors_prime_cons prime_42647363565133 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_495717666243006929 : Nat.Prime 495717666243006929 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 59 495717666243006929 6 [(2, 4), (7, 1), (89, 1), (49730905521971, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_89 (PrimeCertificateTail.factors_prime_cons prime_49730905521971 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_532777407982107227 : Nat.Prime 532777407982107227 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 59 532777407982107227 2 [(2, 1), (479, 1), (1493, 1), (372495031079, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_479 (PrimeCertificateTail.factors_prime_cons prime_1493 (PrimeCertificateTail.factors_prime_cons prime_372495031079 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_657615440178467839 : Nat.Prime 657615440178467839 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 60 657615440178467839 3 [(2, 1), (3, 2), (4339, 1), (34591, 1), (243414659, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_4339 (PrimeCertificateTail.factors_prime_cons prime_34591 (PrimeCertificateTail.factors_prime_cons prime_243414659 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_853707297681823411 : Nat.Prime 853707297681823411 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 60 853707297681823411 3 [(2, 1), (3, 2), (5, 1), (7, 1), (1355090948701307, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_1355090948701307 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_944680293650888021 : Nat.Prime 944680293650888021 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 60 944680293650888021 3 [(2, 2), (5, 1), (1973, 1), (23940200041837, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1973 (PrimeCertificateTail.factors_prime_cons prime_23940200041837 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9589993343677930087 : Nat.Prime 9589993343677930087 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 64 9589993343677930087 5 [(2, 1), (3, 2), (532777407982107227, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_532777407982107227 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10397285270509524913 : Nat.Prime 10397285270509524913 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 64 10397285270509524913 5 [(2, 4), (3, 2), (7, 1), (31, 1), (362723, 1), (917323753, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_362723 (PrimeCertificateTail.factors_prime_cons prime_917323753 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11805894146041700351 : Nat.Prime 11805894146041700351 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 64 11805894146041700351 11 [(2, 1), (5, 2), (823, 1), (286899007194209, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_823 (PrimeCertificateTail.factors_prime_cons prime_286899007194209 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11919960779453449141 : Nat.Prime 11919960779453449141 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 64 11919960779453449141 2 [(2, 2), (3, 1), (5, 1), (11, 1), (59, 1), (193, 1), (229, 1), (6926057423, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_193 (PrimeCertificateTail.factors_prime_cons prime_229 (PrimeCertificateTail.factors_prime_cons prime_6926057423 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12430622867741497831 : Nat.Prime 12430622867741497831 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 64 12430622867741497831 3 [(2, 1), (3, 1), (5, 1), (887, 1), (1152757, 1), (405238079, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_887 (PrimeCertificateTail.factors_prime_cons prime_1152757 (PrimeCertificateTail.factors_prime_cons prime_405238079 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12727816287987777611 : Nat.Prime 12727816287987777611 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 64 12727816287987777611 2 [(2, 1), (5, 1), (8741, 1), (2711827, 1), (53694623, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_8741 (PrimeCertificateTail.factors_prime_cons prime_2711827 (PrimeCertificateTail.factors_prime_cons prime_53694623 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13955272678022343413 : Nat.Prime 13955272678022343413 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 64 13955272678022343413 2 [(2, 2), (3052783, 1), (1142832022291, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3052783 (PrimeCertificateTail.factors_prime_cons prime_1142832022291 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13996313605757945771 : Nat.Prime 13996313605757945771 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 64 13996313605757945771 2 [(2, 1), (5, 1), (7, 1), (11, 1), (1372043, 1), (13248149407, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_1372043 (PrimeCertificateTail.factors_prime_cons prime_13248149407 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_17256156274857262759 : Nat.Prime 17256156274857262759 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 64 17256156274857262759 6 [(2, 1), (3, 1), (257, 1), (1034419, 1), (10818404171, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_257 (PrimeCertificateTail.factors_prime_cons prime_1034419 (PrimeCertificateTail.factors_prime_cons prime_10818404171 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_19602880710043505617 : Nat.Prime 19602880710043505617 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 65 19602880710043505617 11 [(2, 4), (3, 3), (7, 1), (73, 1), (2347, 1), (26717, 1), (1416167, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_2347 (PrimeCertificateTail.factors_prime_cons prime_26717 (PrimeCertificateTail.factors_prime_cons prime_1416167 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_34526900174271957029 : Nat.Prime 34526900174271957029 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 65 34526900174271957029 2 [(2, 2), (659, 1), (13098217061559923, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_659 (PrimeCertificateTail.factors_prime_cons prime_13098217061559923 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_36287153994168020417 : Nat.Prime 36287153994168020417 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 65 36287153994168020417 3 [(2, 6), (11, 1), (1433, 1), (4679, 1), (7687427147, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_1433 (PrimeCertificateTail.factors_prime_cons prime_4679 (PrimeCertificateTail.factors_prime_cons prime_7687427147 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_42985983735938309761 : Nat.Prime 42985983735938309761 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 66 42985983735938309761 11 [(2, 7), (3, 3), (5, 1), (2487614799533467, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_2487614799533467 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_59768818974732432589 : Nat.Prime 59768818974732432589 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 66 59768818974732432589 2 [(2, 2), (3, 1), (3527, 1), (16319, 1), (109843, 1), (787811, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_3527 (PrimeCertificateTail.factors_prime_cons prime_16319 (PrimeCertificateTail.factors_prime_cons prime_109843 (PrimeCertificateTail.factors_prime_cons prime_787811 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_65830438818281601769 : Nat.Prime 65830438818281601769 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 66 65830438818281601769 11 [(2, 3), (3, 1), (263, 1), (75301021, 1), (138502909, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_263 (PrimeCertificateTail.factors_prime_cons prime_75301021 (PrimeCertificateTail.factors_prime_cons prime_138502909 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_67221155606245628291 : Nat.Prime 67221155606245628291 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 66 67221155606245628291 2 [(2, 1), (5, 1), (47, 1), (14947, 1), (123269, 1), (77624749, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_14947 (PrimeCertificateTail.factors_prime_cons prime_123269 (PrimeCertificateTail.factors_prime_cons prime_77624749 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_71114876769521457293 : Nat.Prime 71114876769521457293 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 66 71114876769521457293 3 [(2, 2), (7, 1), (17, 1), (55441, 1), (244637, 1), (11015401, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_55441 (PrimeCertificateTail.factors_prime_cons prime_244637 (PrimeCertificateTail.factors_prime_cons prime_11015401 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_189758137276541822137 : Nat.Prime 189758137276541822137 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 68 189758137276541822137 5 [(2, 3), (3, 1), (79, 1), (100083405736572691, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_79 (PrimeCertificateTail.factors_prime_cons prime_100083405736572691 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_214050360877184182807 : Nat.Prime 214050360877184182807 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 68 214050360877184182807 3 [(2, 1), (3, 3), (7, 1), (13, 1), (257, 1), (697447, 1), (243016901, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_257 (PrimeCertificateTail.factors_prime_cons prime_697447 (PrimeCertificateTail.factors_prime_cons prime_243016901 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_259199606881403788091 : Nat.Prime 259199606881403788091 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 68 259199606881403788091 6 [(2, 1), (5, 1), (165587057, 1), (156533736137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_165587057 (PrimeCertificateTail.factors_prime_cons prime_156533736137 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_288525690275597249411 : Nat.Prime 288525690275597249411 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 68 288525690275597249411 2 [(2, 1), (5, 1), (13, 1), (37, 1), (83, 1), (4127, 1), (175116412321, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_83 (PrimeCertificateTail.factors_prime_cons prime_4127 (PrimeCertificateTail.factors_prime_cons prime_175116412321 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_298575562293128744521 : Nat.Prime 298575562293128744521 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 69 298575562293128744521 11 [(2, 3), (3, 1), (5, 1), (13, 1), (157, 1), (1219073829385631, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_157 (PrimeCertificateTail.factors_prime_cons prime_1219073829385631 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_303659572186758349109 : Nat.Prime 303659572186758349109 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 69 303659572186758349109 2 [(2, 2), (41, 1), (443, 1), (9439, 1), (442805916961, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_443 (PrimeCertificateTail.factors_prime_cons prime_9439 (PrimeCertificateTail.factors_prime_cons prime_442805916961 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_607319144373516698219 : Nat.Prime 607319144373516698219 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 70 607319144373516698219 2 [(2, 1), (303659572186758349109, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_303659572186758349109 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_668509967149928034067 : Nat.Prime 668509967149928034067 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 70 668509967149928034067 2 [(2, 1), (3, 3), (13, 1), (701, 1), (1358478460054883, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_701 (PrimeCertificateTail.factors_prime_cons prime_1358478460054883 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_731965437054585421763 : Nat.Prime 731965437054585421763 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 70 731965437054585421763 2 [(2, 1), (31, 1), (11805894146041700351, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_11805894146041700351 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1587543301681837709389 : Nat.Prime 1587543301681837709389 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 71 1587543301681837709389 2 [(2, 2), (3, 1), (17, 1), (19, 1), (71, 1), (379, 1), (10973, 1), (1387135459, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_379 (PrimeCertificateTail.factors_prime_cons prime_10973 (PrimeCertificateTail.factors_prime_cons prime_1387135459 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2010436864079881533551 : Nat.Prime 2010436864079881533551 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 71 2010436864079881533551 13 [(2, 1), (5, 2), (23, 1), (521, 1), (50909, 1), (65911365493, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_521 (PrimeCertificateTail.factors_prime_cons prime_50909 (PrimeCertificateTail.factors_prime_cons prime_65911365493 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2489410480040197066477 : Nat.Prime 2489410480040197066477 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 72 2489410480040197066477 5 [(2, 2), (3, 6), (853707297681823411, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_853707297681823411 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2702807079173618770531 : Nat.Prime 2702807079173618770531 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 72 2702807079173618770531 19 [(2, 1), (3, 2), (5, 1), (19, 1), (83, 1), (151, 1), (229, 1), (550716914399, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_83 (PrimeCertificateTail.factors_prime_cons prime_151 (PrimeCertificateTail.factors_prime_cons prime_229 (PrimeCertificateTail.factors_prime_cons prime_550716914399 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2963347760796505733971 : Nat.Prime 2963347760796505733971 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 72 2963347760796505733971 3 [(2, 1), (3, 5), (5, 1), (11, 1), (43, 1), (2578191702378223, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_2578191702378223 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5419555200761936530609 : Nat.Prime 5419555200761936530609 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 73 5419555200761936530609 14 [(2, 4), (3, 2), (13, 1), (23, 1), (89, 1), (101, 1), (494167, 1), (28336411, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_89 (PrimeCertificateTail.factors_prime_cons prime_101 (PrimeCertificateTail.factors_prime_cons prime_494167 (PrimeCertificateTail.factors_prime_cons prime_28336411 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5871715945650861763139 : Nat.Prime 5871715945650861763139 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 73 5871715945650861763139 2 [(2, 1), (11, 1), (277, 1), (473428847, 1), (2035203641, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_277 (PrimeCertificateTail.factors_prime_cons prime_473428847 (PrimeCertificateTail.factors_prime_cons prime_2035203641 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8204686076690206987529 : Nat.Prime 8204686076690206987529 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 73 8204686076690206987529 3 [(2, 3), (283, 1), (15661, 1), (231401439823007, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_283 (PrimeCertificateTail.factors_prime_cons prime_15661 (PrimeCertificateTail.factors_prime_cons prime_231401439823007 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_9575547533577462480859 : Nat.Prime 9575547533577462480859 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 74 9575547533577462480859 2 [(2, 1), (3, 2), (2317813, 1), (229515868181137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_2317813 (PrimeCertificateTail.factors_prime_cons prime_229515868181137 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11743431891301723526279 : Nat.Prime 11743431891301723526279 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 74 11743431891301723526279 7 [(2, 1), (5871715945650861763139, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5871715945650861763139 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13831836349099612950599 : Nat.Prime 13831836349099612950599 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 74 13831836349099612950599 11 [(2, 1), (41, 1), (11933, 1), (14135668405814183, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_11933 (PrimeCertificateTail.factors_prime_cons prime_14135668405814183 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23486863782603447052559 : Nat.Prime 23486863782603447052559 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 75 23486863782603447052559 13 [(2, 1), (11743431891301723526279, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11743431891301723526279 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_46973727565206894105119 : Nat.Prime 46973727565206894105119 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 76 46973727565206894105119 7 [(2, 1), (23486863782603447052559, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23486863782603447052559 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_47796700196953714350317 : Nat.Prime 47796700196953714350317 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 76 47796700196953714350317 2 [(2, 2), (7, 1), (6139807, 1), (278025841371571, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_6139807 (PrimeCertificateTail.factors_prime_cons prime_278025841371571 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_51845473030419383933119 : Nat.Prime 51845473030419383933119 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 76 51845473030419383933119 3 [(2, 1), (3, 1), (17, 1), (47, 1), (85577, 1), (126373424376211, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_85577 (PrimeCertificateTail.factors_prime_cons prime_126373424376211 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_72651194610166701922849 : Nat.Prime 72651194610166701922849 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 76 72651194610166701922849 31 [(2, 5), (3, 1), (7, 1), (13, 2), (29, 1), (22059150528732809, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_22059150528732809 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_76051180112065214655959 : Nat.Prime 76051180112065214655959 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 77 76051180112065214655959 17 [(2, 1), (2589551, 1), (14684240648681029, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_2589551 (PrimeCertificateTail.factors_prime_cons prime_14684240648681029 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_106961594743988485450721 : Nat.Prime 106961594743988485450721 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 77 106961594743988485450721 3 [(2, 5), (5, 1), (668509967149928034067, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_668509967149928034067 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_185405785755340363435471 : Nat.Prime 185405785755340363435471 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 78 185405785755340363435471 13 [(2, 1), (3, 1), (5, 1), (23, 2), (29, 1), (402854628675532589, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_402854628675532589 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_339984990087854777204113 : Nat.Prime 339984990087854777204113 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 79 339984990087854777204113 5 [(2, 4), (3, 3), (7, 1), (12641093, 1), (8893922292841, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_12641093 (PrimeCertificateTail.factors_prime_cons prime_8893922292841 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_354578044789733491778939 : Nat.Prime 354578044789733491778939 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 79 354578044789733491778939 2 [(2, 1), (17, 1), (663049, 1), (57432619, 1), (273860047, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_663049 (PrimeCertificateTail.factors_prime_cons prime_57432619 (PrimeCertificateTail.factors_prime_cons prime_273860047 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_709156089579466983557879 : Nat.Prime 709156089579466983557879 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 80 709156089579466983557879 17 [(2, 1), (354578044789733491778939, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_354578044789733491778939 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_805943950896194501888111 : Nat.Prime 805943950896194501888111 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 80 805943950896194501888111 43 [(2, 1), (5, 1), (29, 1), (43, 1), (338407, 1), (190984907471459, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_338407 (PrimeCertificateTail.factors_prime_cons prime_190984907471459 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1086944302416946451321387 : Nat.Prime 1086944302416946451321387 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 80 1086944302416946451321387 2 [(2, 1), (40639147, 1), (87033691, 1), (153654509, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_40639147 (PrimeCertificateTail.factors_prime_cons prime_87033691 (PrimeCertificateTail.factors_prime_cons prime_153654509 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1112042400812951191990033 : Nat.Prime 1112042400812951191990033 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 80 1112042400812951191990033 5 [(2, 4), (3, 1), (11, 1), (61, 1), (34526900174271957029, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_61 (PrimeCertificateTail.factors_prime_cons prime_34526900174271957029 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1433737384191530441586041 : Nat.Prime 1433737384191530441586041 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 81 1433737384191530441586041 3 [(2, 3), (5, 1), (4759, 1), (29339, 1), (256713439910351, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_4759 (PrimeCertificateTail.factors_prime_cons prime_29339 (PrimeCertificateTail.factors_prime_cons prime_256713439910351 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1611887901792389003776223 : Nat.Prime 1611887901792389003776223 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 81 1611887901792389003776223 5 [(2, 1), (805943950896194501888111, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_805943950896194501888111 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1720279708144375744028543 : Nat.Prime 1720279708144375744028543 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 81 1720279708144375744028543 10 [(2, 1), (11, 1), (26515103, 1), (2949056324177987, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_26515103 (PrimeCertificateTail.factors_prime_cons prime_2949056324177987 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1804004772269904283163807 : Nat.Prime 1804004772269904283163807 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 81 1804004772269904283163807 5 [(2, 1), (419, 1), (16217, 1), (17791, 1), (7461442337171, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_419 (PrimeCertificateTail.factors_prime_cons prime_16217 (PrimeCertificateTail.factors_prime_cons prime_17791 (PrimeCertificateTail.factors_prime_cons prime_7461442337171 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1936457088873945813083861 : Nat.Prime 1936457088873945813083861 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 81 1936457088873945813083861 2 [(2, 2), (5, 1), (7, 1), (13831836349099612950599, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13831836349099612950599 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8049257113000822858923307 : Nat.Prime 8049257113000822858923307 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 83 8049257113000822858923307 2 [(2, 1), (3, 1), (327689, 1), (2057791, 1), (1989488454449, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_327689 (PrimeCertificateTail.factors_prime_cons prime_2057791 (PrimeCertificateTail.factors_prime_cons prime_1989488454449 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12140361850026243444980519 : Nat.Prime 12140361850026243444980519 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 84 12140361850026243444980519 13 [(2, 1), (127, 1), (47796700196953714350317, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_127 (PrimeCertificateTail.factors_prime_cons prime_47796700196953714350317 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14414875074356588575448179 : Nat.Prime 14414875074356588575448179 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 84 14414875074356588575448179 2 [(2, 1), (3, 1), (31, 1), (16547, 1), (203363, 1), (23030678453093, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_16547 (PrimeCertificateTail.factors_prime_cons prime_203363 (PrimeCertificateTail.factors_prime_cons prime_23030678453093 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16939144144317215830439347 : Nat.Prime 16939144144317215830439347 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 84 16939144144317215830439347 3 [(2, 1), (3, 1), (7, 1), (19, 1), (29, 1), (731965437054585421763, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_731965437054585421763 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_36391003473054232401630221 : Nat.Prime 36391003473054232401630221 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 85 36391003473054232401630221 2 [(2, 2), (5, 1), (11, 1), (9256763, 1), (17869491975785327, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_9256763 (PrimeCertificateTail.factors_prime_cons prime_17869491975785327 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_39825743474681339864475827 : Nat.Prime 39825743474681339864475827 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 86 39825743474681339864475827 2 [(2, 1), (13, 1), (241, 1), (32740751, 1), (194126517901411, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_241 (PrimeCertificateTail.factors_prime_cons prime_32740751 (PrimeCertificateTail.factors_prime_cons prime_194126517901411 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_41286712995465017856685033 : Nat.Prime 41286712995465017856685033 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 86 41286712995465017856685033 7 [(2, 3), (3, 1), (1720279708144375744028543, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1720279708144375744028543 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_50347884310722591140180387 : Nat.Prime 50347884310722591140180387 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 86 50347884310722591140180387 2 [(2, 1), (13, 1), (1936457088873945813083861, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_1936457088873945813083861 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_122143558456763199238880401 : Nat.Prime 122143558456763199238880401 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 87 122143558456763199238880401 11 [(2, 4), (3, 1), (5, 2), (13, 1), (131, 1), (59768818974732432589, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_131 (PrimeCertificateTail.factors_prime_cons prime_59768818974732432589 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_332048907769232134777901939 : Nat.Prime 332048907769232134777901939 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 89 332048907769232134777901939 2 [(2, 1), (103, 1), (1611887901792389003776223, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_103 (PrimeCertificateTail.factors_prime_cons prime_1611887901792389003776223 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_339743192111857639074234611 : Nat.Prime 339743192111857639074234611 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 89 339743192111857639074234611 2 [(2, 1), (5, 1), (67, 1), (727, 1), (8641, 1), (11959, 1), (6749672148391, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_67 (PrimeCertificateTail.factors_prime_cons prime_727 (PrimeCertificateTail.factors_prime_cons prime_8641 (PrimeCertificateTail.factors_prime_cons prime_11959 (PrimeCertificateTail.factors_prime_cons prime_6749672148391 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_638936794469887310027453341 : Nat.Prime 638936794469887310027453341 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 90 638936794469887310027453341 2 [(2, 2), (3, 1), (5, 1), (7, 1), (59, 1), (73, 1), (151, 1), (631, 1), (1459, 1), (2141, 1), (23311, 1), (50909, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_151 (PrimeCertificateTail.factors_prime_cons prime_631 (PrimeCertificateTail.factors_prime_cons prime_1459 (PrimeCertificateTail.factors_prime_cons prime_2141 (PrimeCertificateTail.factors_prime_cons prime_23311 (PrimeCertificateTail.factors_prime_cons prime_50909 PrimeCertificateTail.factors_prime_nil))))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_664097815538464269555803879 : Nat.Prime 664097815538464269555803879 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 90 664097815538464269555803879 7 [(2, 1), (332048907769232134777901939, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_332048907769232134777901939 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_804087185379094096525913167 : Nat.Prime 804087185379094096525913167 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 90 804087185379094096525913167 3 [(2, 1), (3, 2), (13, 1), (41419247, 1), (109020797, 1), (760984361, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_41419247 (PrimeCertificateTail.factors_prime_cons prime_109020797 (PrimeCertificateTail.factors_prime_cons prime_760984361 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1111785634359752860817033441 : Nat.Prime 1111785634359752860817033441 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 90 1111785634359752860817033441 3 [(2, 5), (5, 1), (809, 1), (3943, 1), (408433, 1), (1818781, 1), (2932409, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_809 (PrimeCertificateTail.factors_prime_cons prime_3943 (PrimeCertificateTail.factors_prime_cons prime_408433 (PrimeCertificateTail.factors_prime_cons prime_1818781 (PrimeCertificateTail.factors_prime_cons prime_2932409 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1607688180908628031590360953 : Nat.Prime 1607688180908628031590360953 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 91 1607688180908628031590360953 3 [(2, 3), (439, 1), (923449, 1), (495717666243006929, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_439 (PrimeCertificateTail.factors_prime_cons prime_923449 (PrimeCertificateTail.factors_prime_cons prime_495717666243006929 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1793551536392300393836110149 : Nat.Prime 1793551536392300393836110149 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 91 1793551536392300393836110149 2 [(2, 2), (11, 1), (41, 1), (83407, 1), (11919960779453449141, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_83407 (PrimeCertificateTail.factors_prime_cons prime_11919960779453449141 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2014216503298235361192677761 : Nat.Prime 2014216503298235361192677761 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 91 2014216503298235361192677761 11 [(2, 7), (3, 2), (5, 1), (227, 1), (258697, 1), (5954789541874429, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_227 (PrimeCertificateTail.factors_prime_cons prime_258697 (PrimeCertificateTail.factors_prime_cons prime_5954789541874429 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2953365520107135773151187537 : Nat.Prime 2953365520107135773151187537 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 92 2953365520107135773151187537 5 [(2, 4), (3, 1), (7, 1), (31, 1), (5107, 1), (12119, 1), (4581245714503187, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_5107 (PrimeCertificateTail.factors_prime_cons prime_12119 (PrimeCertificateTail.factors_prime_cons prime_4581245714503187 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4107475279134790781923905071 : Nat.Prime 4107475279134790781923905071 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 92 4107475279134790781923905071 11 [(2, 1), (5, 1), (13, 2), (52369, 1), (445447, 1), (104188055880421, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_52369 (PrimeCertificateTail.factors_prime_cons prime_445447 (PrimeCertificateTail.factors_prime_cons prime_104188055880421 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7191625398519156121844896963 : Nat.Prime 7191625398519156121844896963 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 93 7191625398519156121844896963 14 [(2, 1), (3, 1), (4793, 1), (43063, 1), (66951503, 1), (86736873851, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_4793 (PrimeCertificateTail.factors_prime_cons prime_43063 (PrimeCertificateTail.factors_prime_cons prime_66951503 (PrimeCertificateTail.factors_prime_cons prime_86736873851 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10309655452758619943622313921 : Nat.Prime 10309655452758619943622313921 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 94 10309655452758619943622313921 7 [(2, 6), (3, 1), (5, 1), (17683, 1), (607319144373516698219, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17683 (PrimeCertificateTail.factors_prime_cons prime_607319144373516698219 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_22313985080348235451874193923 : Nat.Prime 22313985080348235451874193923 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 95 22313985080348235451874193923 2 [(2, 1), (919, 1), (12140361850026243444980519, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_919 (PrimeCertificateTail.factors_prime_cons prime_12140361850026243444980519 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_33853108084733450667017133029 : Nat.Prime 33853108084733450667017133029 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 95 33853108084733450667017133029 2 [(2, 2), (11, 2), (42491, 1), (370493, 1), (4442999119440559, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_42491 (PrimeCertificateTail.factors_prime_cons prime_370493 (PrimeCertificateTail.factors_prime_cons prime_4442999119440559 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_84179842077657862011867889681 : Nat.Prime 84179842077657862011867889681 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 97 84179842077657862011867889681 29 [(2, 4), (3, 2), (5, 1), (7, 1), (13, 1), (17, 1), (241, 1), (257, 1), (6619, 1), (184349833435309, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_241 (PrimeCertificateTail.factors_prime_cons prime_257 (PrimeCertificateTail.factors_prime_cons prime_6619 (PrimeCertificateTail.factors_prime_cons prime_184349833435309 PrimeCertificateTail.factors_prime_nil))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_103091071207360273657871323133 : Nat.Prime 103091071207360273657871323133 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 97 103091071207360273657871323133 2 [(2, 2), (31, 1), (7933, 1), (1926299, 1), (7822391, 1), (6955024969, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_7933 (PrimeCertificateTail.factors_prime_cons prime_1926299 (PrimeCertificateTail.factors_prime_cons prime_7822391 (PrimeCertificateTail.factors_prime_cons prime_6955024969 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_155797208610543615966446575433 : Nat.Prime 155797208610543615966446575433 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 97 155797208610543615966446575433 3 [(2, 3), (71, 1), (101, 1), (331, 1), (8204686076690206987529, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_101 (PrimeCertificateTail.factors_prime_cons prime_331 (PrimeCertificateTail.factors_prime_cons prime_8204686076690206987529 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_178520614772106306654927957623 : Nat.Prime 178520614772106306654927957623 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 98 178520614772106306654927957623 5 [(2, 1), (11, 1), (7297, 1), (1112042400812951191990033, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_7297 (PrimeCertificateTail.factors_prime_cons prime_1112042400812951191990033 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_189315400602183926909222251097 : Nat.Prime 189315400602183926909222251097 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 98 189315400602183926909222251097 3 [(2, 3), (101, 1), (197, 1), (1553, 1), (85952539, 1), (8910010011913, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_101 (PrimeCertificateTail.factors_prime_cons prime_197 (PrimeCertificateTail.factors_prime_cons prime_1553 (PrimeCertificateTail.factors_prime_cons prime_85952539 (PrimeCertificateTail.factors_prime_cons prime_8910010011913 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_216325571371977898252136061079 : Nat.Prime 216325571371977898252136061079 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 98 216325571371977898252136061079 13 [(2, 1), (3, 1), (37, 1), (47, 1), (4173176551, 1), (4968099310706717, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_4173176551 (PrimeCertificateTail.factors_prime_cons prime_4968099310706717 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_424016256666473652734289507851 : Nat.Prime 424016256666473652734289507851 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 99 424016256666473652734289507851 6 [(2, 1), (5, 2), (885623, 1), (9575547533577462480859, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_885623 (PrimeCertificateTail.factors_prime_cons prime_9575547533577462480859 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_540874942540007916527966572439 : Nat.Prime 540874942540007916527966572439 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 99 540874942540007916527966572439 11 [(2, 1), (73, 1), (257, 1), (14414875074356588575448179, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_257 (PrimeCertificateTail.factors_prime_cons prime_14414875074356588575448179 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_619861972153828287543634001113 : Nat.Prime 619861972153828287543634001113 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 99 619861972153828287543634001113 5 [(2, 3), (3, 1), (139303, 1), (185405785755340363435471, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_139303 (PrimeCertificateTail.factors_prime_cons prime_185405785755340363435471 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1172173755856520786029161149681 : Nat.Prime 1172173755856520786029161149681 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 100 1172173755856520786029161149681 3 [(2, 4), (5, 1), (24953, 1), (141761, 1), (11378137, 1), (364041850451, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_24953 (PrimeCertificateTail.factors_prime_cons prime_141761 (PrimeCertificateTail.factors_prime_cons prime_11378137 (PrimeCertificateTail.factors_prime_cons prime_364041850451 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2479447888615313150174536004453 : Nat.Prime 2479447888615313150174536004453 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 101 2479447888615313150174536004453 2 [(2, 2), (619861972153828287543634001113, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_619861972153828287543634001113 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2840358781426230422358003578467 : Nat.Prime 2840358781426230422358003578467 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 102 2840358781426230422358003578467 2 [(2, 1), (3, 2), (47, 1), (809, 1), (778091, 1), (3298811, 1), (1616837937719, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_809 (PrimeCertificateTail.factors_prime_cons prime_778091 (PrimeCertificateTail.factors_prime_cons prime_3298811 (PrimeCertificateTail.factors_prime_cons prime_1616837937719 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3290823391227432730334064090113 : Nat.Prime 3290823391227432730334064090113 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 102 3290823391227432730334064090113 3 [(2, 10), (42257, 1), (76051180112065214655959, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_42257 (PrimeCertificateTail.factors_prime_cons prime_76051180112065214655959 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4343120887421908819253041590787 : Nat.Prime 4343120887421908819253041590787 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 102 4343120887421908819253041590787 2 [(2, 1), (3, 1), (31, 1), (79, 1), (5701, 1), (51845473030419383933119, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_79 (PrimeCertificateTail.factors_prime_cons prime_5701 (PrimeCertificateTail.factors_prime_cons prime_51845473030419383933119 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12132778857768913697098255590329 : Nat.Prime 12132778857768913697098255590329 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 104 12132778857768913697098255590329 3 [(2, 3), (103, 1), (1202737455611, 1), (12242277911876227, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_103 (PrimeCertificateTail.factors_prime_cons prime_1202737455611 (PrimeCertificateTail.factors_prime_cons prime_12242277911876227 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_12237339558540666665230837020871 : Nat.Prime 12237339558540666665230837020871 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 104 12237339558540666665230837020871 6 [(2, 1), (3, 1), (5, 1), (4051, 1), (341263537, 1), (295062233360608367, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_4051 (PrimeCertificateTail.factors_prime_cons prime_341263537 (PrimeCertificateTail.factors_prime_cons prime_295062233360608367 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_22931834581646620857729065862251 : Nat.Prime 22931834581646620857729065862251 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 105 22931834581646620857729065862251 2 [(2, 1), (5, 3), (201767, 1), (220783, 1), (9022603, 1), (228218673203, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_201767 (PrimeCertificateTail.factors_prime_cons prime_220783 (PrimeCertificateTail.factors_prime_cons prime_9022603 (PrimeCertificateTail.factors_prime_cons prime_228218673203 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_38389424568087733056397428854887 : Nat.Prime 38389424568087733056397428854887 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 105 38389424568087733056397428854887 3 [(2, 1), (3, 4), (7, 1), (33853108084733450667017133029, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_33853108084733450667017133029 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_40914730849445883852795624306827 : Nat.Prime 40914730849445883852795624306827 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 106 40914730849445883852795624306827 2 [(2, 1), (239843, 1), (2930519, 1), (36354389, 1), (800610467101, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_239843 (PrimeCertificateTail.factors_prime_cons prime_2930519 (PrimeCertificateTail.factors_prime_cons prime_36354389 (PrimeCertificateTail.factors_prime_cons prime_800610467101 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_327287121297221335823038752587797 : Nat.Prime 327287121297221335823038752587797 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 109 327287121297221335823038752587797 2 [(2, 2), (3, 1), (11, 1), (2479447888615313150174536004453, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_2479447888615313150174536004453 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_345104800800160264457290054000583 : Nat.Prime 345104800800160264457290054000583 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 109 345104800800160264457290054000583 5 [(2, 1), (158749993, 1), (1086944302416946451321387, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_158749993 (PrimeCertificateTail.factors_prime_cons prime_1086944302416946451321387 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1151524422482295553314574782122753 : Nat.Prime 1151524422482295553314574782122753 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 110 1151524422482295553314574782122753 3 [(2, 8), (66915574937, 1), (67221155606245628291, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_66915574937 (PrimeCertificateTail.factors_prime_cons prime_67221155606245628291 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1633443406052321022151033199937271 : Nat.Prime 1633443406052321022151033199937271 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 111 1633443406052321022151033199937271 6 [(2, 1), (3, 1), (5, 1), (47, 1), (8171, 1), (3907121, 1), (36287153994168020417, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_8171 (PrimeCertificateTail.factors_prime_cons prime_3907121 (PrimeCertificateTail.factors_prime_cons prime_36287153994168020417 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3213314873944149554664589441207961 : Nat.Prime 3213314873944149554664589441207961 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 112 3213314873944149554664589441207961 3 [(2, 3), (5, 1), (13, 1), (317, 1), (751, 1), (16007, 1), (138599, 1), (11699860933871633, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_317 (PrimeCertificateTail.factors_prime_cons prime_751 (PrimeCertificateTail.factors_prime_cons prime_16007 (PrimeCertificateTail.factors_prime_cons prime_138599 (PrimeCertificateTail.factors_prime_cons prime_11699860933871633 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3876483337668253258820925695357773 : Nat.Prime 3876483337668253258820925695357773 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 112 3876483337668253258820925695357773 5 [(2, 2), (3, 1), (53899, 1), (1105891, 1), (5419555200761936530609, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_53899 (PrimeCertificateTail.factors_prime_cons prime_1105891 (PrimeCertificateTail.factors_prime_cons prime_5419555200761936530609 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4198073142147721452796909830197123 : Nat.Prime 4198073142147721452796909830197123 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 112 4198073142147721452796909830197123 2 [(2, 1), (13, 1), (17, 1), (61, 1), (173, 1), (4742981, 1), (189758137276541822137, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_61 (PrimeCertificateTail.factors_prime_cons prime_173 (PrimeCertificateTail.factors_prime_cons prime_4742981 (PrimeCertificateTail.factors_prime_cons prime_189758137276541822137 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13453890779540632945331892129844577 : Nat.Prime 13453890779540632945331892129844577 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 114 13453890779540632945331892129844577 3 [(2, 5), (17, 1), (293, 1), (26861, 1), (106675511, 1), (29457403856038493, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_293 (PrimeCertificateTail.factors_prime_cons prime_26861 (PrimeCertificateTail.factors_prime_cons prime_106675511 (PrimeCertificateTail.factors_prime_cons prime_29457403856038493 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26132002426208438976124533221487701 : Nat.Prime 26132002426208438976124533221487701 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 115 26132002426208438976124533221487701 2 [(2, 2), (5, 2), (15426991, 1), (16939144144317215830439347, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_15426991 (PrimeCertificateTail.factors_prime_cons prime_16939144144317215830439347 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26738519122199959920112090795384667 : Nat.Prime 26738519122199959920112090795384667 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 115 26738519122199959920112090795384667 2 [(2, 1), (11, 1), (53, 1), (22931834581646620857729065862251, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_22931834581646620857729065862251 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_35935754933151062487322730398619963 : Nat.Prime 35935754933151062487322730398619963 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 115 35935754933151062487322730398619963 5 [(2, 1), (11, 1), (1633443406052321022151033199937271, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_1633443406052321022151033199937271 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_296382978260558467693592189430392731 : Nat.Prime 296382978260558467693592189430392731 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 118 296382978260558467693592189430392731 2 [(2, 1), (3, 3), (5, 1), (7, 1), (97, 1), (39157, 1), (41286712995465017856685033, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_97 (PrimeCertificateTail.factors_prime_cons prime_39157 (PrimeCertificateTail.factors_prime_cons prime_41286712995465017856685033 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_350998126605583711474469783834930563 : Nat.Prime 350998126605583711474469783834930563 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 119 350998126605583711474469783834930563 2 [(2, 1), (3, 3), (31, 1), (41, 1), (3181, 1), (1607688180908628031590360953, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_3181 (PrimeCertificateTail.factors_prime_cons prime_1607688180908628031590360953 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1230274911478272435634683113330012357 : Nat.Prime 1230274911478272435634683113330012357 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 120 1230274911478272435634683113330012357 3 [(2, 2), (7, 1), (11, 1), (29, 1), (67, 1), (401, 1), (632351, 1), (160549733, 1), (50497104989753, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_67 (PrimeCertificateTail.factors_prime_cons prime_401 (PrimeCertificateTail.factors_prime_cons prime_632351 (PrimeCertificateTail.factors_prime_cons prime_160549733 (PrimeCertificateTail.factors_prime_cons prime_50497104989753 PrimeCertificateTail.factors_prime_nil)))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1847096285968266262316658809289429179 : Nat.Prime 1847096285968266262316658809289429179 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 121 1847096285968266262316658809289429179 2 [(2, 1), (12986708055155473, 1), (71114876769521457293, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_12986708055155473 (PrimeCertificateTail.factors_prime_cons prime_71114876769521457293 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_26686991002929002298458789833649870207 : Nat.Prime 26686991002929002298458789833649870207 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 125 26686991002929002298458789833649870207 5 [(2, 1), (31, 1), (191, 1), (661, 1), (126510749, 1), (1932281371, 1), (13946823316397, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_191 (PrimeCertificateTail.factors_prime_cons prime_661 (PrimeCertificateTail.factors_prime_cons prime_126510749 (PrimeCertificateTail.factors_prime_cons prime_1932281371 (PrimeCertificateTail.factors_prime_cons prime_13946823316397 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_39311790179825375685140615789512223057 : Nat.Prime 39311790179825375685140615789512223057 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 125 39311790179825375685140615789512223057 3 [(2, 4), (7, 1), (350998126605583711474469783834930563, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_350998126605583711474469783834930563 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_151478134516586595521742197225750446471 : Nat.Prime 151478134516586595521742197225750446471 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 127 151478134516586595521742197225750446471 3 [(2, 1), (3, 1), (5, 1), (1867, 1), (17359, 1), (155797208610543615966446575433, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1867 (PrimeCertificateTail.factors_prime_cons prime_17359 (PrimeCertificateTail.factors_prime_cons prime_155797208610543615966446575433 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_185164708183320344002433602367803421057 : Nat.Prime 185164708183320344002433602367803421057 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 128 185164708183320344002433602367803421057 5 [(2, 7), (37, 1), (5923, 1), (61713037, 1), (106961594743988485450721, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_5923 (PrimeCertificateTail.factors_prime_cons prime_61713037 (PrimeCertificateTail.factors_prime_cons prime_106961594743988485450721 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_473594954758022295575859639536740081949 : Nat.Prime 473594954758022295575859639536740081949 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 129 473594954758022295575859639536740081949 2 [(2, 2), (37, 1), (1264561, 1), (53634802387081, 1), (47180102841917011, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_1264561 (PrimeCertificateTail.factors_prime_cons prime_53634802387081 (PrimeCertificateTail.factors_prime_cons prime_47180102841917011 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3332964747299766192043804842620461579027 : Nat.Prime 3332964747299766192043804842620461579027 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 132 3332964747299766192043804842620461579027 2 [(2, 1), (3, 2), (185164708183320344002433602367803421057, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_185164708183320344002433602367803421057 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_73374515737827811476257193713648359769027 : Nat.Prime 73374515737827811476257193713648359769027 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 136 73374515737827811476257193713648359769027 2 [(2, 1), (7, 1), (1123, 1), (7027573627, 1), (664097815538464269555803879, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_1123 (PrimeCertificateTail.factors_prime_cons prime_7027573627 (PrimeCertificateTail.factors_prime_cons prime_664097815538464269555803879 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_762551893101410166019390283047520363896913 : Nat.Prime 762551893101410166019390283047520363896913 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 140 762551893101410166019390283047520363896913 3 [(2, 4), (7, 1), (293, 1), (1223, 1), (31607, 1), (299008537, 1), (2010436864079881533551, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_293 (PrimeCertificateTail.factors_prime_cons prime_1223 (PrimeCertificateTail.factors_prime_cons prime_31607 (PrimeCertificateTail.factors_prime_cons prime_299008537 (PrimeCertificateTail.factors_prime_cons prime_2010436864079881533551 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1107078482467467853720581278889732451290109 : Nat.Prime 1107078482467467853720581278889732451290109 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 140 1107078482467467853720581278889732451290109 2 [(2, 2), (3, 1), (11, 1), (23, 1), (9498719, 1), (38389424568087733056397428854887, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_9498719 (PrimeCertificateTail.factors_prime_cons prime_38389424568087733056397428854887 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1189980207532778630563853548397406764019157 : Nat.Prime 1189980207532778630563853548397406764019157 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 140 1189980207532778630563853548397406764019157 2 [(2, 2), (3, 1), (7, 3), (293, 1), (5087, 1), (1588051, 1), (122143558456763199238880401, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_293 (PrimeCertificateTail.factors_prime_cons prime_5087 (PrimeCertificateTail.factors_prime_cons prime_1588051 (PrimeCertificateTail.factors_prime_cons prime_122143558456763199238880401 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_10361515725095558848019601260161313671774129 : Nat.Prime 10361515725095558848019601260161313671774129 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 143 10361515725095558848019601260161313671774129 7 [(2, 4), (3, 2), (17, 1), (14281, 1), (296382978260558467693592189430392731, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_14281 (PrimeCertificateTail.factors_prime_cons prime_296382978260558467693592189430392731 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_94013762978258450865220078014080746322052871 : Nat.Prime 94013762978258450865220078014080746322052871 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 147 94013762978258450865220078014080746322052871 6 [(2, 1), (3, 1), (5, 1), (53, 1), (7499, 1), (76483879, 1), (103091071207360273657871323133, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_7499 (PrimeCertificateTail.factors_prime_cons prime_76483879 (PrimeCertificateTail.factors_prime_cons prime_103091071207360273657871323133 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_292355934483472896545949927067383861415852091 : Nat.Prime 292355934483472896545949927067383861415852091 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 148 292355934483472896545949927067383861415852091 6 [(2, 1), (5, 1), (1118765909, 1), (26132002426208438976124533221487701, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1118765909 (PrimeCertificateTail.factors_prime_cons prime_26132002426208438976124533221487701 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_339920732694583095214369270178413114415762119 : Nat.Prime 339920732694583095214369270178413114415762119 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 148 339920732694583095214369270178413114415762119 6 [(2, 1), (3, 1), (31, 1), (37, 1), (1374473, 1), (35935754933151062487322730398619963, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_1374473 (PrimeCertificateTail.factors_prime_cons prime_35935754933151062487322730398619963 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_404748079409674662660139056654373108181491757 : Nat.Prime 404748079409674662660139056654373108181491757 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 149 404748079409674662660139056654373108181491757 2 [(2, 2), (7, 1), (29, 1), (401, 1), (1373, 1), (318743, 1), (2840358781426230422358003578467, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_401 (PrimeCertificateTail.factors_prime_cons prime_1373 (PrimeCertificateTail.factors_prime_cons prime_318743 (PrimeCertificateTail.factors_prime_cons prime_2840358781426230422358003578467 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_164322521926866705123308338287325929372456383623 : Nat.Prime 164322521926866705123308338287325929372456383623 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 157 164322521926866705123308338287325929372456383623 3 [(2, 1), (3, 1), (7, 1), (11, 1), (29, 1), (43, 1), (231839, 1), (1230274911478272435634683113330012357, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_231839 (PrimeCertificateTail.factors_prime_cons prime_1230274911478272435634683113330012357 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_225849428310598461764357593613140194365272400407 : Nat.Prime 225849428310598461764357593613140194365272400407 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 158 225849428310598461764357593613140194365272400407 10 [(2, 1), (3, 2), (31, 1), (404748079409674662660139056654373108181491757, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_404748079409674662660139056654373108181491757 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_295572080558695119810214298159999281267451017009 : Nat.Prime 295572080558695119810214298159999281267451017009 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 158 295572080558695119810214298159999281267451017009 11 [(2, 4), (3, 2), (7, 1), (107, 1), (630982306189, 1), (4343120887421908819253041590787, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_107 (PrimeCertificateTail.factors_prime_cons prime_630982306189 (PrimeCertificateTail.factors_prime_cons prime_4343120887421908819253041590787 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_610641767108299318611139874166838793296618978231 : Nat.Prime 610641767108299318611139874166838793296618978231 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 159 610641767108299318611139874166838793296618978231 3 [(2, 1), (3, 1), (5, 1), (6451, 1), (80263, 1), (39311790179825375685140615789512223057, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_6451 (PrimeCertificateTail.factors_prime_cons prime_80263 (PrimeCertificateTail.factors_prime_cons prime_39311790179825375685140615789512223057 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1296742820490142542215717680197112294752174759709 : Nat.Prime 1296742820490142542215717680197112294752174759709 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 160 1296742820490142542215717680197112294752174759709 6 [(2, 2), (3, 3), (283, 1), (4523, 1), (91246489, 1), (5957401160339, 1), (17256156274857262759, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_283 (PrimeCertificateTail.factors_prime_cons prime_4523 (PrimeCertificateTail.factors_prime_cons prime_91246489 (PrimeCertificateTail.factors_prime_cons prime_5957401160339 (PrimeCertificateTail.factors_prime_cons prime_17256156274857262759 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1842478654431617153237739865843236362808120442033 : Nat.Prime 1842478654431617153237739865843236362808120442033 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 161 1842478654431617153237739865843236362808120442033 7 [(2, 4), (3, 1), (53, 1), (145007, 1), (1288423, 1), (3876483337668253258820925695357773, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_145007 (PrimeCertificateTail.factors_prime_cons prime_1288423 (PrimeCertificateTail.factors_prime_cons prime_3876483337668253258820925695357773 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_11054871926589702919426439195059418176848722652199 : Nat.Prime 11054871926589702919426439195059418176848722652199 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 163 11054871926589702919426439195059418176848722652199 3 [(2, 1), (3, 1), (1842478654431617153237739865843236362808120442033, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_1842478654431617153237739865843236362808120442033 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_52298462279025209978684633766512986696370470666289 : Nat.Prime 52298462279025209978684633766512986696370470666289 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 166 52298462279025209978684633766512986696370470666289 3 [(2, 4), (19, 1), (53, 1), (9917690476217, 1), (327287121297221335823038752587797, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_53 (PrimeCertificateTail.factors_prime_cons prime_9917690476217 (PrimeCertificateTail.factors_prime_cons prime_327287121297221335823038752587797 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_70619037816216207761780489686051839991737200616257 : Nat.Prime 70619037816216207761780489686051839991737200616257 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 166 70619037816216207761780489686051839991737200616257 3 [(2, 6), (331, 1), (19332793, 1), (965897081, 1), (178520614772106306654927957623, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_331 (PrimeCertificateTail.factors_prime_cons prime_19332793 (PrimeCertificateTail.factors_prime_cons prime_965897081 (PrimeCertificateTail.factors_prime_cons prime_178520614772106306654927957623 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_177481493204192384635191674982229247543963988672871 : Nat.Prime 177481493204192384635191674982229247543963988672871 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 167 177481493204192384635191674982229247543963988672871 15 [(2, 1), (3, 1), (5, 1), (17, 1), (4742831, 1), (73374515737827811476257193713648359769027, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_4742831 (PrimeCertificateTail.factors_prime_cons prime_73374515737827811476257193713648359769027 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3022609658964033971593861545523690629320902803791569 : Nat.Prime 3022609658964033971593861545523690629320902803791569 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 172 3022609658964033971593861545523690629320902803791569 7 [(2, 4), (3, 2), (7043, 1), (32999, 1), (7380301351, 1), (12237339558540666665230837020871, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7043 (PrimeCertificateTail.factors_prime_cons prime_32999 (PrimeCertificateTail.factors_prime_cons prime_7380301351 (PrimeCertificateTail.factors_prime_cons prime_12237339558540666665230837020871 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_4275029030188396355701910355229255046951520549136427 : Nat.Prime 4275029030188396355701910355229255046951520549136427 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 172 4275029030188396355701910355229255046951520549136427 2 [(2, 1), (13, 1), (17, 1), (33083, 1), (292355934483472896545949927067383861415852091, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_33083 (PrimeCertificateTail.factors_prime_cons prime_292355934483472896545949927067383861415852091 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_24525366661649580547847354769606749991288543225769837 : Nat.Prime 24525366661649580547847354769606749991288543225769837 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 175 24525366661649580547847354769606749991288543225769837 5 [(2, 2), (3, 1), (137, 1), (467, 1), (3083, 1), (10361515725095558848019601260161313671774129, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_137 (PrimeCertificateTail.factors_prime_cons prime_467 (PrimeCertificateTail.factors_prime_cons prime_3083 (PrimeCertificateTail.factors_prime_cons prime_10361515725095558848019601260161313671774129 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_567422938667392961875865342479449950136989747622049806409 : Nat.Prime 567422938667392961875865342479449950136989747622049806409 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 189 567422938667392961875865342479449950136989747622049806409 7 [(2, 3), (3, 5), (987523, 1), (295572080558695119810214298159999281267451017009, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_987523 (PrimeCertificateTail.factors_prime_cons prime_295572080558695119810214298159999281267451017009 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_568465986304507338847700923557190733158632425880034517209 : Nat.Prime 568465986304507338847700923557190733158632425880034517209 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 189 568465986304507338847700923557190733158632425880034517209 13 [(2, 3), (3, 2), (7, 1), (137, 1), (457, 1), (63199, 1), (47837851, 1), (425737246857625907, 1), (13996313605757945771, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_137 (PrimeCertificateTail.factors_prime_cons prime_457 (PrimeCertificateTail.factors_prime_cons prime_63199 (PrimeCertificateTail.factors_prime_cons prime_47837851 (PrimeCertificateTail.factors_prime_cons prime_425737246857625907 (PrimeCertificateTail.factors_prime_cons prime_13996313605757945771 PrimeCertificateTail.factors_prime_nil)))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_63150539248327098478386437139560908317285352027693063202718751 : Nat.Prime 63150539248327098478386437139560908317285352027693063202718751 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 206 63150539248327098478386437139560908317285352027693063202718751 6 [(2, 1), (3, 2), (5, 6), (73, 1), (2333, 1), (6763, 1), (1158301, 1), (8784221, 1), (14422619, 1), (138522533, 1), (9589993343677930087, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_2333 (PrimeCertificateTail.factors_prime_cons prime_6763 (PrimeCertificateTail.factors_prime_cons prime_1158301 (PrimeCertificateTail.factors_prime_cons prime_8784221 (PrimeCertificateTail.factors_prime_cons prime_14422619 (PrimeCertificateTail.factors_prime_cons prime_138522533 (PrimeCertificateTail.factors_prime_cons prime_9589993343677930087 PrimeCertificateTail.factors_prime_nil)))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_278444088062603102059597672955707126977853674702289170359985965419 : Nat.Prime 278444088062603102059597672955707126977853674702289170359985965419 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 218 278444088062603102059597672955707126977853674702289170359985965419 3 [(2, 1), (3, 1), (61, 1), (73, 1), (21107, 1), (2781983, 1), (177481493204192384635191674982229247543963988672871, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_61 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_21107 (PrimeCertificateTail.factors_prime_cons prime_2781983 (PrimeCertificateTail.factors_prime_cons prime_177481493204192384635191674982229247543963988672871 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_418137898754185052600531485843146464098077679746641270742121903207 : Nat.Prime 418137898754185052600531485843146464098077679746641270742121903207 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 218 418137898754185052600531485843146464098077679746641270742121903207 3 [(2, 1), (3, 1), (139, 1), (2101129, 1), (390763741, 1), (610641767108299318611139874166838793296618978231, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_139 (PrimeCertificateTail.factors_prime_cons prime_2101129 (PrimeCertificateTail.factors_prime_cons prime_390763741 (PrimeCertificateTail.factors_prime_cons prime_610641767108299318611139874166838793296618978231 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3653258208376201256211225299627637186662584519274094028797911958707 : Nat.Prime 3653258208376201256211225299627637186662584519274094028797911958707 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 222 3653258208376201256211225299627637186662584519274094028797911958707 2 [(2, 1), (7, 2), (17, 1), (19, 1), (25447, 1), (410262163, 1), (11054871926589702919426439195059418176848722652199, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_25447 (PrimeCertificateTail.factors_prime_cons prime_410262163 (PrimeCertificateTail.factors_prime_cons prime_11054871926589702919426439195059418176848722652199 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_23877558370585153535255125267231814835993843079185883107034076803873 : Nat.Prime 23877558370585153535255125267231814835993843079185883107034076803873 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 224 23877558370585153535255125267231814835993843079185883107034076803873 13 [(2, 5), (3, 3), (7, 1), (71, 1), (73, 1), (12183418997, 1), (54294344049046663, 1), (1151524422482295553314574782122753, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_12183418997 (PrimeCertificateTail.factors_prime_cons prime_54294344049046663 (PrimeCertificateTail.factors_prime_cons prime_1151524422482295553314574782122753 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_68838971896238025747683618422058447907382347833535663609364000139443 : Nat.Prime 68838971896238025747683618422058447907382347833535663609364000139443 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 226 68838971896238025747683618422058447907382347833535663609364000139443 2 [(2, 1), (3, 3), (359, 1), (643, 1), (51349, 1), (39888097, 1), (101032308749, 1), (26686991002929002298458789833649870207, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_359 (PrimeCertificateTail.factors_prime_cons prime_643 (PrimeCertificateTail.factors_prime_cons prime_51349 (PrimeCertificateTail.factors_prime_cons prime_39888097 (PrimeCertificateTail.factors_prime_cons prime_101032308749 (PrimeCertificateTail.factors_prime_cons prime_26686991002929002298458789833649870207 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_348617281940870129668993831481177797181563587560517385283866303791667 : Nat.Prime 348617281940870129668993831481177797181563587560517385283866303791667 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 228 348617281940870129668993831481177797181563587560517385283866303791667 2 [(2, 1), (3, 2), (23, 1), (1484026591, 1), (567422938667392961875865342479449950136989747622049806409, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_1484026591 (PrimeCertificateTail.factors_prime_cons prime_567422938667392961875865342479449950136989747622049806409 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_887234487130789848428484691700484728639889183357745881296758912773107 : Nat.Prime 887234487130789848428484691700484728639889183357745881296758912773107 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 230 887234487130789848428484691700484728639889183357745881296758912773107 2 [(2, 1), (59, 1), (607, 1), (1259, 1), (5927, 1), (549193, 1), (3022609658964033971593861545523690629320902803791569, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_607 (PrimeCertificateTail.factors_prime_cons prime_1259 (PrimeCertificateTail.factors_prime_cons prime_5927 (PrimeCertificateTail.factors_prime_cons prime_549193 (PrimeCertificateTail.factors_prime_cons prime_3022609658964033971593861545523690629320902803791569 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_403490498290157349128745905611228492463725136128598084994764663274674989 : Nat.Prime 403490498290157349128745905611228492463725136128598084994764663274674989 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 238 403490498290157349128745905611228492463725136128598084994764663274674989 2 [(2, 2), (3, 1), (743, 1), (58411, 1), (279649, 1), (1485679661, 1), (153698588941734073, 1), (12132778857768913697098255590329, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_743 (PrimeCertificateTail.factors_prime_cons prime_58411 (PrimeCertificateTail.factors_prime_cons prime_279649 (PrimeCertificateTail.factors_prime_cons prime_1485679661 (PrimeCertificateTail.factors_prime_cons prime_153698588941734073 (PrimeCertificateTail.factors_prime_cons prime_12132778857768913697098255590329 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_442079688503172860176607217752424068059658864615965341384647107224486419 : Nat.Prime 442079688503172860176607217752424068059658864615965341384647107224486419 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 239 442079688503172860176607217752424068059658864615965341384647107224486419 6 [(2, 1), (157, 1), (281, 1), (8813737453, 1), (568465986304507338847700923557190733158632425880034517209, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_157 (PrimeCertificateTail.factors_prime_cons prime_281 (PrimeCertificateTail.factors_prime_cons prime_8813737453 (PrimeCertificateTail.factors_prime_cons prime_568465986304507338847700923557190733158632425880034517209 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7824014352675487694927737992266062346307059298143358512403763641606751951 : Nat.Prime 7824014352675487694927737992266062346307059298143358512403763641606751951 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 243 7824014352675487694927737992266062346307059298143358512403763641606751951 7 [(2, 1), (3, 1), (5, 2), (7, 2), (3823, 1), (278444088062603102059597672955707126977853674702289170359985965419, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_3823 (PrimeCertificateTail.factors_prime_cons prime_278444088062603102059597672955707126977853674702289170359985965419 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_62387979114933294948044711750370640007149776220711510797121543107711815539 : Nat.Prime 62387979114933294948044711750370640007149776220711510797121543107711815539 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 246 62387979114933294948044711750370640007149776220711510797121543107711815539 3 [(2, 1), (3, 1), (414451, 1), (5868639165502499, 1), (4275029030188396355701910355229255046951520549136427, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_414451 (PrimeCertificateTail.factors_prime_cons prime_5868639165502499 (PrimeCertificateTail.factors_prime_cons prime_4275029030188396355701910355229255046951520549136427 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3618502788666131106986593281521497120414687020801267626233049500247285301353 : Nat.Prime 3618502788666131106986593281521497120414687020801267626233049500247285301353 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 252 3618502788666131106986593281521497120414687020801267626233049500247285301353 3 [(2, 3), (19, 1), (59, 1), (403490498290157349128745905611228492463725136128598084994764663274674989, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_403490498290157349128745905611228492463725136128598084994764663274674989 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7237005577332262213973186563042994240829374041602535252466099000494570602917 : Nat.Prime 7237005577332262213973186563042994240829374041602535252466099000494570602917 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 253 7237005577332262213973186563042994240829374041602535252466099000494570602917 2 [(2, 2), (488473, 1), (9546334169963, 1), (1793551536392300393836110149, 1), (216325571371977898252136061079, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_488473 (PrimeCertificateTail.factors_prime_cons prime_9546334169963 (PrimeCertificateTail.factors_prime_cons prime_1793551536392300393836110149 (PrimeCertificateTail.factors_prime_cons prime_216325571371977898252136061079 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14474011154664524427946373126085988481658748083205070504932198000989141205031 : Nat.Prime 14474011154664524427946373126085988481658748083205070504932198000989141205031 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 254 14474011154664524427946373126085988481658748083205070504932198000989141205031 11 [(2, 1), (5, 1), (83, 1), (197, 1), (517396487, 1), (3271389001471, 1), (52298462279025209978684633766512986696370470666289, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_83 (PrimeCertificateTail.factors_prime_cons prime_197 (PrimeCertificateTail.factors_prime_cons prime_517396487 (PrimeCertificateTail.factors_prime_cons prime_3271389001471 (PrimeCertificateTail.factors_prime_cons prime_52298462279025209978684633766512986696370470666289 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_28948022309329048855892746252171976963317496166410141009864396001978282410063 : Nat.Prime 28948022309329048855892746252171976963317496166410141009864396001978282410063 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 255 28948022309329048855892746252171976963317496166410141009864396001978282410063 5 [(2, 1), (14474011154664524427946373126085988481658748083205070504932198000989141205031, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_14474011154664524427946373126085988481658748083205070504932198000989141205031 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_37832332191535233504237262411245679798248741967461843141727881218302284740419 : Nat.Prime 37832332191535233504237262411245679798248741967461843141727881218302284740419 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 255 37832332191535233504237262411245679798248741967461843141727881218302284740419 2 [(2, 1), (3, 2), (97463, 1), (101347, 1), (8454217, 1), (356405789, 1), (70619037816216207761780489686051839991737200616257, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_97463 (PrimeCertificateTail.factors_prime_cons prime_101347 (PrimeCertificateTail.factors_prime_cons prime_8454217 (PrimeCertificateTail.factors_prime_cons prime_356405789 (PrimeCertificateTail.factors_prime_cons prime_70619037816216207761780489686051839991737200616257 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_57896044618658097711785492504343953926634992332820282019728792003956564820411 : Nat.Prime 57896044618658097711785492504343953926634992332820282019728792003956564820411 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 256 57896044618658097711785492504343953926634992332820282019728792003956564820411 2 [(2, 1), (3, 2), (5, 1), (41, 1), (317, 1), (719, 1), (68838971896238025747683618422058447907382347833535663609364000139443, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_317 (PrimeCertificateTail.factors_prime_cons prime_719 (PrimeCertificateTail.factors_prime_cons prime_68838971896238025747683618422058447907382347833535663609364000139443 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_115792089237316195423570985008687907853269984665640564039457584007913129640293 : Nat.Prime 115792089237316195423570985008687907853269984665640564039457584007913129640293 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 257 115792089237316195423570985008687907853269984665640564039457584007913129640293 5 [(2, 2), (3, 1), (17, 1), (24499, 1), (944680293650888021, 1), (24525366661649580547847354769606749991288543225769837, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_24499 (PrimeCertificateTail.factors_prime_cons prime_944680293650888021 (PrimeCertificateTail.factors_prime_cons prime_24525366661649580547847354769606749991288543225769837 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_231584178474632390847141970017375815706539969331281128078915168015826259280769 : Nat.Prime 231584178474632390847141970017375815706539969331281128078915168015826259280769 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 258 231584178474632390847141970017375815706539969331281128078915168015826259280769 3 [(2, 7), (29, 1), (62387979114933294948044711750370640007149776220711510797121543107711815539, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_62387979114933294948044711750370640007149776220711510797121543107711815539 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_463168356949264781694283940034751631413079938662562256157830336031652518560209 : Nat.Prime 463168356949264781694283940034751631413079938662562256157830336031652518560209 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 259 463168356949264781694283940034751631413079938662562256157830336031652518560209 11 [(2, 4), (3, 1), (15289, 1), (28366831, 1), (35959331, 1), (477136111, 1), (1296742820490142542215717680197112294752174759709, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_15289 (PrimeCertificateTail.factors_prime_cons prime_28366831 (PrimeCertificateTail.factors_prime_cons prime_35959331 (PrimeCertificateTail.factors_prime_cons prime_477136111 (PrimeCertificateTail.factors_prime_cons prime_1296742820490142542215717680197112294752174759709 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_926336713898529563388567880069503262826159877325124512315660672063305037120477 : Nat.Prime 926336713898529563388567880069503262826159877325124512315660672063305037120477 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 260 926336713898529563388567880069503262826159877325124512315660672063305037120477 2 [(2, 2), (3, 2), (163, 1), (179, 1), (401, 1), (248683, 1), (649593611, 1), (2710209871, 1), (110358448987, 1), (152451167920523, 1), (298575562293128744521, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_163 (PrimeCertificateTail.factors_prime_cons prime_179 (PrimeCertificateTail.factors_prime_cons prime_401 (PrimeCertificateTail.factors_prime_cons prime_248683 (PrimeCertificateTail.factors_prime_cons prime_649593611 (PrimeCertificateTail.factors_prime_cons prime_2710209871 (PrimeCertificateTail.factors_prime_cons prime_110358448987 (PrimeCertificateTail.factors_prime_cons prime_152451167920523 (PrimeCertificateTail.factors_prime_cons prime_298575562293128744521 PrimeCertificateTail.factors_prime_nil)))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1852673427797059126777135760139006525652319754650249024631321344126610074239541 : Nat.Prime 1852673427797059126777135760139006525652319754650249024631321344126610074239541 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 261 1852673427797059126777135760139006525652319754650249024631321344126610074239541 2 [(2, 2), (5, 1), (1187, 1), (6396985603, 1), (15023517079, 1), (36391003473054232401630221, 1), (22313985080348235451874193923, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_1187 (PrimeCertificateTail.factors_prime_cons prime_6396985603 (PrimeCertificateTail.factors_prime_cons prime_15023517079 (PrimeCertificateTail.factors_prime_cons prime_36391003473054232401630221 (PrimeCertificateTail.factors_prime_cons prime_22313985080348235451874193923 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3705346855594118253554271520278013051304639509300498049262642688253220148478963 : Nat.Prime 3705346855594118253554271520278013051304639509300498049262642688253220148478963 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 262 3705346855594118253554271520278013051304639509300498049262642688253220148478963 2 [(2, 1), (11, 3), (51315066071, 1), (288525690275597249411, 1), (94013762978258450865220078014080746322052871, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_51315066071 (PrimeCertificateTail.factors_prime_cons prime_288525690275597249411 (PrimeCertificateTail.factors_prime_cons prime_94013762978258450865220078014080746322052871 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7410693711188236507108543040556026102609279018600996098525285376506440296955983 : Nat.Prime 7410693711188236507108543040556026102609279018600996098525285376506440296955983 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 263 7410693711188236507108543040556026102609279018600996098525285376506440296955983 5 [(2, 1), (19, 1), (29, 1), (41, 1), (103, 1), (379, 1), (1042753213, 1), (34935511127059061, 1), (1587543301681837709389, 1), (72651194610166701922849, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_103 (PrimeCertificateTail.factors_prime_cons prime_379 (PrimeCertificateTail.factors_prime_cons prime_1042753213 (PrimeCertificateTail.factors_prime_cons prime_34935511127059061 (PrimeCertificateTail.factors_prime_cons prime_1587543301681837709389 (PrimeCertificateTail.factors_prime_cons prime_72651194610166701922849 PrimeCertificateTail.factors_prime_nil))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14821387422376473014217086081112052205218558037201992197050570753012880593913451 : Nat.Prime 14821387422376473014217086081112052205218558037201992197050570753012880593913451 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 264 14821387422376473014217086081112052205218558037201992197050570753012880593913451 7 [(2, 1), (3, 2), (5, 2), (11, 1), (819602533, 1), (3653258208376201256211225299627637186662584519274094028797911958707, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_819602533 (PrimeCertificateTail.factors_prime_cons prime_3653258208376201256211225299627637186662584519274094028797911958707 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_29642774844752946028434172162224104410437116074403984394101141506025761187824241 : Nat.Prime 29642774844752946028434172162224104410437116074403984394101141506025761187824241 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 265 29642774844752946028434172162224104410437116074403984394101141506025761187824241 3 [(2, 4), (5, 1), (10985644337, 1), (40232063423, 1), (231770608636670291, 1), (13955272678022343413, 1), (259199606881403788091, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_10985644337 (PrimeCertificateTail.factors_prime_cons prime_40232063423 (PrimeCertificateTail.factors_prime_cons prime_231770608636670291 (PrimeCertificateTail.factors_prime_cons prime_13955272678022343413 (PrimeCertificateTail.factors_prime_cons prime_259199606881403788091 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_59285549689505892056868344324448208820874232148807968788202283012051522375647309 : Nat.Prime 59285549689505892056868344324448208820874232148807968788202283012051522375647309 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 266 59285549689505892056868344324448208820874232148807968788202283012051522375647309 2 [(2, 2), (3, 1), (13, 1), (811, 1), (19353333925433, 1), (147350127753457, 1), (164322521926866705123308338287325929372456383623, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_811 (PrimeCertificateTail.factors_prime_cons prime_19353333925433 (PrimeCertificateTail.factors_prime_cons prime_147350127753457 (PrimeCertificateTail.factors_prime_cons prime_164322521926866705123308338287325929372456383623 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_118571099379011784113736688648896417641748464297615937576404566024103044751295893 : Nat.Prime 118571099379011784113736688648896417641748464297615937576404566024103044751295893 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 267 118571099379011784113736688648896417641748464297615937576404566024103044751295893 2 [(2, 2), (73, 1), (487, 1), (588811, 1), (773407, 1), (2862703, 1), (8435797, 1), (159257017, 1), (236361033598597, 1), (2014216503298235361192677761, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_73 (PrimeCertificateTail.factors_prime_cons prime_487 (PrimeCertificateTail.factors_prime_cons prime_588811 (PrimeCertificateTail.factors_prime_cons prime_773407 (PrimeCertificateTail.factors_prime_cons prime_2862703 (PrimeCertificateTail.factors_prime_cons prime_8435797 (PrimeCertificateTail.factors_prime_cons prime_159257017 (PrimeCertificateTail.factors_prime_cons prime_236361033598597 (PrimeCertificateTail.factors_prime_cons prime_2014216503298235361192677761 PrimeCertificateTail.factors_prime_nil))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_237142198758023568227473377297792835283496928595231875152809132048206089502589237 : Nat.Prime 237142198758023568227473377297792835283496928595231875152809132048206089502589237 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 268 237142198758023568227473377297792835283496928595231875152809132048206089502589237 2 [(2, 2), (59285549689505892056868344324448208820874232148807968788202283012051522375647309, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_59285549689505892056868344324448208820874232148807968788202283012051522375647309 PrimeCertificateTail.factors_prime_nil))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_474284397516047136454946754595585670566993857190463750305618264096412179005177977 : Nat.Prime 474284397516047136454946754595585670566993857190463750305618264096412179005177977 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 269 474284397516047136454946754595585670566993857190463750305618264096412179005177977 3 [(2, 3), (17, 1), (29, 1), (149, 1), (3391, 1), (16987, 1), (961109, 1), (9091343, 1), (4912990483, 1), (1753945401977, 1), (282967465462901, 1), (657615440178467839, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_149 (PrimeCertificateTail.factors_prime_cons prime_3391 (PrimeCertificateTail.factors_prime_cons prime_16987 (PrimeCertificateTail.factors_prime_cons prime_961109 (PrimeCertificateTail.factors_prime_cons prime_9091343 (PrimeCertificateTail.factors_prime_cons prime_4912990483 (PrimeCertificateTail.factors_prime_cons prime_1753945401977 (PrimeCertificateTail.factors_prime_cons prime_282967465462901 (PrimeCertificateTail.factors_prime_cons prime_657615440178467839 PrimeCertificateTail.factors_prime_nil))))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_948568795032094272909893509191171341133987714380927500611236528192824358010355957 : Nat.Prime 948568795032094272909893509191171341133987714380927500611236528192824358010355957 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 270 948568795032094272909893509191171341133987714380927500611236528192824358010355957 2 [(2, 2), (3, 1), (23, 1), (258727837706153, 1), (7191625398519156121844896963, 1), (1847096285968266262316658809289429179, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_258727837706153 (PrimeCertificateTail.factors_prime_cons prime_7191625398519156121844896963 (PrimeCertificateTail.factors_prime_cons prime_1847096285968266262316658809289429179 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1897137590064188545819787018382342682267975428761855001222473056385648716020711557 : Nat.Prime 1897137590064188545819787018382342682267975428761855001222473056385648716020711557 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 271 1897137590064188545819787018382342682267975428761855001222473056385648716020711557 3 [(2, 2), (7, 1), (19, 1), (29, 1), (587, 1), (36899, 1), (353333, 1), (13163221, 1), (74459571089, 1), (97097032471, 1), (62466704193077, 1), (2702807079173618770531, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_587 (PrimeCertificateTail.factors_prime_cons prime_36899 (PrimeCertificateTail.factors_prime_cons prime_353333 (PrimeCertificateTail.factors_prime_cons prime_13163221 (PrimeCertificateTail.factors_prime_cons prime_74459571089 (PrimeCertificateTail.factors_prime_cons prime_97097032471 (PrimeCertificateTail.factors_prime_cons prime_62466704193077 (PrimeCertificateTail.factors_prime_cons prime_2702807079173618770531 PrimeCertificateTail.factors_prime_nil))))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2639495777480610150705790634271085470981531031320841740831266861058293865767946367 : Nat.Prime 2639495777480610150705790634271085470981531031320841740831266861058293865767946367 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 271 2639495777480610150705790634271085470981531031320841740831266861058293865767946367 5 [(2, 1), (3, 2), (7, 1), (186956053, 1), (23272548489347, 1), (4107475279134790781923905071, 1), (1172173755856520786029161149681, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_186956053 (PrimeCertificateTail.factors_prime_cons prime_23272548489347 (PrimeCertificateTail.factors_prime_cons prime_4107475279134790781923905071 (PrimeCertificateTail.factors_prime_cons prime_1172173755856520786029161149681 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3794275180128377091639574036764685364535950857523710002444946112771297432041424291 : Nat.Prime 3794275180128377091639574036764685364535950857523710002444946112771297432041424291 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 272 3794275180128377091639574036764685364535950857523710002444946112771297432041424291 2 [(2, 1), (5, 1), (19, 1), (211, 1), (147047, 1), (540874942540007916527966572439, 1), (1189980207532778630563853548397406764019157, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_211 (PrimeCertificateTail.factors_prime_cons prime_147047 (PrimeCertificateTail.factors_prime_cons prime_540874942540007916527966572439 (PrimeCertificateTail.factors_prime_cons prime_1189980207532778630563853548397406764019157 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7588550360256754183279148073529370729071901715047420004889892225542594864082845859 : Nat.Prime 7588550360256754183279148073529370729071901715047420004889892225542594864082845859 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 273 7588550360256754183279148073529370729071901715047420004889892225542594864082845859 2 [(2, 1), (44160927873467, 1), (3213314873944149554664589441207961, 1), (26738519122199959920112090795384667, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_44160927873467 (PrimeCertificateTail.factors_prime_cons prime_3213314873944149554664589441207961 (PrimeCertificateTail.factors_prime_cons prime_26738519122199959920112090795384667 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15177100720513508366558296147058741458143803430094840009779784451085189728165691931 : Nat.Prime 15177100720513508366558296147058741458143803430094840009779784451085189728165691931 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 274 15177100720513508366558296147058741458143803430094840009779784451085189728165691931 10 [(2, 1), (3, 1), (5, 1), (7, 2), (1523, 1), (19445659, 1), (348617281940870129668993831481177797181563587560517385283866303791667, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_1523 (PrimeCertificateTail.factors_prime_cons prime_19445659 (PrimeCertificateTail.factors_prime_cons prime_348617281940870129668993831481177797181563587560517385283866303791667 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_30354201441027016733116592294117482916287606860189680019559568902170379456331382847 : Nat.Prime 30354201441027016733116592294117482916287606860189680019559568902170379456331382847 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 275 30354201441027016733116592294117482916287606860189680019559568902170379456331382847 3 [(2, 1), (3, 1), (60609719, 1), (157003663, 1), (636689093, 1), (57134901376297, 1), (42985983735938309761, 1), (339984990087854777204113, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_60609719 (PrimeCertificateTail.factors_prime_cons prime_157003663 (PrimeCertificateTail.factors_prime_cons prime_636689093 (PrimeCertificateTail.factors_prime_cons prime_57134901376297 (PrimeCertificateTail.factors_prime_cons prime_42985983735938309761 (PrimeCertificateTail.factors_prime_cons prime_339984990087854777204113 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_60708402882054033466233184588234965832575213720379360039119137804340758912662766203 : Nat.Prime 60708402882054033466233184588234965832575213720379360039119137804340758912662766203 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 276 60708402882054033466233184588234965832575213720379360039119137804340758912662766203 3 [(2, 1), (3, 2), (47, 1), (2677, 1), (24989, 1), (9822419, 1), (881815031927, 1), (3283588482143, 1), (12727816287987777611, 1), (2963347760796505733971, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_47 (PrimeCertificateTail.factors_prime_cons prime_2677 (PrimeCertificateTail.factors_prime_cons prime_24989 (PrimeCertificateTail.factors_prime_cons prime_9822419 (PrimeCertificateTail.factors_prime_cons prime_881815031927 (PrimeCertificateTail.factors_prime_cons prime_3283588482143 (PrimeCertificateTail.factors_prime_cons prime_12727816287987777611 (PrimeCertificateTail.factors_prime_cons prime_2963347760796505733971 PrimeCertificateTail.factors_prime_nil))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_66274418498105895809619169529160559714879551012439727803899783701114005465422891197 : Nat.Prime 66274418498105895809619169529160559714879551012439727803899783701114005465422891197 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 276 66274418498105895809619169529160559714879551012439727803899783701114005465422891197 2 [(2, 2), (7, 1), (13, 1), (19, 1), (31, 1), (103, 1), (1327, 1), (622549, 1), (681943, 1), (4440847, 1), (15966187, 1), (7941336391, 1), (14807473717, 1), (638936794469887310027453341, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_13 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_103 (PrimeCertificateTail.factors_prime_cons prime_1327 (PrimeCertificateTail.factors_prime_cons prime_622549 (PrimeCertificateTail.factors_prime_cons prime_681943 (PrimeCertificateTail.factors_prime_cons prime_4440847 (PrimeCertificateTail.factors_prime_cons prime_15966187 (PrimeCertificateTail.factors_prime_cons prime_7941336391 (PrimeCertificateTail.factors_prime_cons prime_14807473717 (PrimeCertificateTail.factors_prime_cons prime_638936794469887310027453341 PrimeCertificateTail.factors_prime_nil))))))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_121416805764108066932466369176469931665150427440758720078238275608681517825325532883 : Nat.Prime 121416805764108066932466369176469931665150427440758720078238275608681517825325532883 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 277 121416805764108066932466369176469931665150427440758720078238275608681517825325532883 2 [(2, 1), (23, 1), (2639495777480610150705790634271085470981531031320841740831266861058293865767946367, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_2639495777480610150705790634271085470981531031320841740831266861058293865767946367 PrimeCertificateTail.factors_prime_nil)))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_242833611528216133864932738352939863330300854881517440156476551217363035650651062737 : Nat.Prime 242833611528216133864932738352939863330300854881517440156476551217363035650651062737 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 278 242833611528216133864932738352939863330300854881517440156476551217363035650651062737 3 [(2, 4), (653, 1), (46973727565206894105119, 1), (1433737384191530441586041, 1), (345104800800160264457290054000583, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_653 (PrimeCertificateTail.factors_prime_cons prime_46973727565206894105119 (PrimeCertificateTail.factors_prime_cons prime_1433737384191530441586041 (PrimeCertificateTail.factors_prime_cons prime_345104800800160264457290054000583 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_357272439949559369364498741484785086279063326722232555632517224779568604175670528401 : Nat.Prime 357272439949559369364498741484785086279063326722232555632517224779568604175670528401 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 278 357272439949559369364498741484785086279063326722232555632517224779568604175670528401 3 [(2, 4), (5, 2), (11, 1), (17, 1), (31, 1), (41, 1), (43, 1), (71, 1), (113, 1), (127, 1), (281, 1), (61681, 1), (86171, 1), (122921, 1), (7416361, 1), (15790321, 1), (47392381, 1), (84179842077657862011867889681, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_71 (PrimeCertificateTail.factors_prime_cons prime_113 (PrimeCertificateTail.factors_prime_cons prime_127 (PrimeCertificateTail.factors_prime_cons prime_281 (PrimeCertificateTail.factors_prime_cons prime_61681 (PrimeCertificateTail.factors_prime_cons prime_86171 (PrimeCertificateTail.factors_prime_cons prime_122921 (PrimeCertificateTail.factors_prime_cons prime_7416361 (PrimeCertificateTail.factors_prime_cons prime_15790321 (PrimeCertificateTail.factors_prime_cons prime_47392381 (PrimeCertificateTail.factors_prime_cons prime_84179842077657862011867889681 PrimeCertificateTail.factors_prime_nil))))))))))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_485667223056432267729865476705879726660601709763034880312953102434726071301302125813 : Nat.Prime 485667223056432267729865476705879726660601709763034880312953102434726071301302125813 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 279 485667223056432267729865476705879726660601709763034880312953102434726071301302125813 5 [(2, 2), (3, 1), (7557493, 1), (11494631221, 1), (222446571052529, 1), (709156089579466983557879, 1), (2953365520107135773151187537, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_7557493 (PrimeCertificateTail.factors_prime_cons prime_11494631221 (PrimeCertificateTail.factors_prime_cons prime_222446571052529 (PrimeCertificateTail.factors_prime_cons prime_709156089579466983557879 (PrimeCertificateTail.factors_prime_cons prime_2953365520107135773151187537 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_971334446112864535459730953411759453321203419526069760625906204869452142602604250119 : Nat.Prime 971334446112864535459730953411759453321203419526069760625906204869452142602604250119 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 280 971334446112864535459730953411759453321203419526069760625906204869452142602604250119 3 [(2, 1), (3, 1), (37, 1), (2720881, 1), (37154559389503, 1), (10309655452758619943622313921, 1), (4198073142147721452796909830197123, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_37 (PrimeCertificateTail.factors_prime_cons prime_2720881 (PrimeCertificateTail.factors_prime_cons prime_37154559389503 (PrimeCertificateTail.factors_prime_cons prime_10309655452758619943622313921 (PrimeCertificateTail.factors_prime_cons prime_4198073142147721452796909830197123 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1942668892225729070919461906823518906642406839052139521251812409738904285205208498827 : Nat.Prime 1942668892225729070919461906823518906642406839052139521251812409738904285205208498827 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 281 1942668892225729070919461906823518906642406839052139521251812409738904285205208498827 2 [(2, 1), (3, 3), (31, 1), (2087, 1), (6079, 1), (1448477243063, 1), (63150539248327098478386437139560908317285352027693063202718751, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_2087 (PrimeCertificateTail.factors_prime_cons prime_6079 (PrimeCertificateTail.factors_prime_cons prime_1448477243063 (PrimeCertificateTail.factors_prime_cons prime_63150539248327098478386437139560908317285352027693063202718751 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3885337784451458141838923813647037813284813678104279042503624819477808570410416998019 : Nat.Prime 3885337784451458141838923813647037813284813678104279042503624819477808570410416998019 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 282 3885337784451458141838923813647037813284813678104279042503624819477808570410416998019 2 [(2, 1), (3, 1), (743, 1), (15940853, 1), (9093032813, 1), (1804004772269904283163807, 1), (3332964747299766192043804842620461579027, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_743 (PrimeCertificateTail.factors_prime_cons prime_15940853 (PrimeCertificateTail.factors_prime_cons prime_9093032813 (PrimeCertificateTail.factors_prime_cons prime_1804004772269904283163807 (PrimeCertificateTail.factors_prime_cons prime_3332964747299766192043804842620461579027 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7770675568902916283677847627294075626569627356208558085007249638955617140820833992863 : Nat.Prime 7770675568902916283677847627294075626569627356208558085007249638955617140820833992863 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 283 7770675568902916283677847627294075626569627356208558085007249638955617140820833992863 5 [(2, 1), (3, 1), (712414468873, 1), (8049257113000822858923307, 1), (225849428310598461764357593613140194365272400407, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_712414468873 (PrimeCertificateTail.factors_prime_cons prime_8049257113000822858923307 (PrimeCertificateTail.factors_prime_cons prime_225849428310598461764357593613140194365272400407 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15541351137805832567355695254588151253139254712417116170014499277911234281641667986959 : Nat.Prime 15541351137805832567355695254588151253139254712417116170014499277911234281641667986959 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 284 15541351137805832567355695254588151253139254712417116170014499277911234281641667986959 13 [(2, 1), (41, 1), (101, 1), (193, 1), (257, 1), (37832332191535233504237262411245679798248741967461843141727881218302284740419, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_41 (PrimeCertificateTail.factors_prime_cons prime_101 (PrimeCertificateTail.factors_prime_cons prime_193 (PrimeCertificateTail.factors_prime_cons prime_257 (PrimeCertificateTail.factors_prime_cons prime_37832332191535233504237262411245679798248741967461843141727881218302284740419 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_31082702275611665134711390509176302506278509424834232340028998555822468563283335971231 : Nat.Prime 31082702275611665134711390509176302506278509424834232340028998555822468563283335971231 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 285 31082702275611665134711390509176302506278509424834232340028998555822468563283335971231 17 [(2, 1), (5, 1), (43, 1), (1901, 1), (29423, 1), (488397607547903117, 1), (804087185379094096525913167, 1), (3290823391227432730334064090113, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_43 (PrimeCertificateTail.factors_prime_cons prime_1901 (PrimeCertificateTail.factors_prime_cons prime_29423 (PrimeCertificateTail.factors_prime_cons prime_488397607547903117 (PrimeCertificateTail.factors_prime_cons prime_804087185379094096525913167 (PrimeCertificateTail.factors_prime_cons prime_3290823391227432730334064090113 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_62165404551223330269422781018352605012557018849668464680057997111644937126566671942787 : Nat.Prime 62165404551223330269422781018352605012557018849668464680057997111644937126566671942787 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 286 62165404551223330269422781018352605012557018849668464680057997111644937126566671942787 2 [(2, 1), (7, 1), (67, 1), (66274418498105895809619169529160559714879551012439727803899783701114005465422891197, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_7 (PrimeCertificateTail.factors_prime_cons prime_67 (PrimeCertificateTail.factors_prime_cons prime_66274418498105895809619169529160559714879551012439727803899783701114005465422891197 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_124330809102446660538845562036705210025114037699336929360115994223289874253133343883609 : Nat.Prime 124330809102446660538845562036705210025114037699336929360115994223289874253133343883609 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 287 124330809102446660538845562036705210025114037699336929360115994223289874253133343883609 11 [(2, 3), (3, 3), (17, 1), (23, 1), (359, 1), (1499, 1), (1017926821, 1), (2361339617501, 1), (7513239112629253, 1), (151478134516586595521742197225750446471, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_23 (PrimeCertificateTail.factors_prime_cons prime_359 (PrimeCertificateTail.factors_prime_cons prime_1499 (PrimeCertificateTail.factors_prime_cons prime_1017926821 (PrimeCertificateTail.factors_prime_cons prime_2361339617501 (PrimeCertificateTail.factors_prime_cons prime_7513239112629253 (PrimeCertificateTail.factors_prime_cons prime_151478134516586595521742197225750446471 PrimeCertificateTail.factors_prime_nil))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_248661618204893321077691124073410420050228075398673858720231988446579748506266687766593 : Nat.Prime 248661618204893321077691124073410420050228075398673858720231988446579748506266687766593 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 288 248661618204893321077691124073410420050228075398673858720231988446579748506266687766593 7 [(2, 6), (3, 1), (563, 1), (5203536083, 1), (442079688503172860176607217752424068059658864615965341384647107224486419, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_563 (PrimeCertificateTail.factors_prime_cons prime_5203536083 (PrimeCertificateTail.factors_prime_cons prime_442079688503172860176607217752424068059658864615965341384647107224486419 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_497323236409786642155382248146820840100456150797347717440463976893159497012533375534193 : Nat.Prime 497323236409786642155382248146820840100456150797347717440463976893159497012533375534193 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 289 497323236409786642155382248146820840100456150797347717440463976893159497012533375534193 13 [(2, 4), (3, 1), (29, 1), (357272439949559369364498741484785086279063326722232555632517224779568604175670528401, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_357272439949559369364498741484785086279063326722232555632517224779568604175670528401 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_994646472819573284310764496293641680200912301594695434880927953786318994025066751067131 : Nat.Prime 994646472819573284310764496293641680200912301594695434880927953786318994025066751067131 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 290 994646472819573284310764496293641680200912301594695434880927953786318994025066751067131 10 [(2, 1), (3, 1), (5, 1), (17, 1), (43457149, 1), (50582341, 1), (887234487130789848428484691700484728639889183357745881296758912773107, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_43457149 (PrimeCertificateTail.factors_prime_cons prime_50582341 (PrimeCertificateTail.factors_prime_cons prime_887234487130789848428484691700484728639889183357745881296758912773107 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1989292945639146568621528992587283360401824603189390869761855907572637988050133502133073 : Nat.Prime 1989292945639146568621528992587283360401824603189390869761855907572637988050133502133073 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 291 1989292945639146568621528992587283360401824603189390869761855907572637988050133502133073 5 [(2, 4), (3, 1), (47939, 1), (110494051, 1), (7824014352675487694927737992266062346307059298143358512403763641606751951, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_47939 (PrimeCertificateTail.factors_prime_cons prime_110494051 (PrimeCertificateTail.factors_prime_cons prime_7824014352675487694927737992266062346307059298143358512403763641606751951 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3978585891278293137243057985174566720803649206378781739523711815145275976100267004265101 : Nat.Prime 3978585891278293137243057985174566720803649206378781739523711815145275976100267004265101 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 292 3978585891278293137243057985174566720803649206378781739523711815145275976100267004265101 6 [(2, 2), (3, 1), (5, 2), (371237, 1), (867072400955737, 1), (12430622867741497831, 1), (65830438818281601769, 1), (50347884310722591140180387, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_371237 (PrimeCertificateTail.factors_prime_cons prime_867072400955737 (PrimeCertificateTail.factors_prime_cons prime_12430622867741497831 (PrimeCertificateTail.factors_prime_cons prime_65830438818281601769 (PrimeCertificateTail.factors_prime_cons prime_50347884310722591140180387 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7957171782556586274486115970349133441607298412757563479047423630290551952200534008530591 : Nat.Prime 7957171782556586274486115970349133441607298412757563479047423630290551952200534008530591 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 293 7957171782556586274486115970349133441607298412757563479047423630290551952200534008530591 11 [(2, 1), (3, 2), (5, 1), (19, 1), (79, 1), (3987259, 1), (1283402011260217, 1), (10397285270509524913, 1), (1107078482467467853720581278889732451290109, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_19 (PrimeCertificateTail.factors_prime_cons prime_79 (PrimeCertificateTail.factors_prime_cons prime_3987259 (PrimeCertificateTail.factors_prime_cons prime_1283402011260217 (PrimeCertificateTail.factors_prime_cons prime_10397285270509524913 (PrimeCertificateTail.factors_prime_cons prime_1107078482467467853720581278889732451290109 PrimeCertificateTail.factors_prime_nil)))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_15914343565113172548972231940698266883214596825515126958094847260581103904401068017058533 : Nat.Prime 15914343565113172548972231940698266883214596825515126958094847260581103904401068017058533 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 294 15914343565113172548972231940698266883214596825515126958094847260581103904401068017058533 2 [(2, 2), (11, 1), (29, 1), (163, 1), (193, 1), (2179, 1), (428143, 1), (1186051, 1), (4463497, 1), (189315400602183926909222251097, 1), (424016256666473652734289507851, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_11 (PrimeCertificateTail.factors_prime_cons prime_29 (PrimeCertificateTail.factors_prime_cons prime_163 (PrimeCertificateTail.factors_prime_cons prime_193 (PrimeCertificateTail.factors_prime_cons prime_2179 (PrimeCertificateTail.factors_prime_cons prime_428143 (PrimeCertificateTail.factors_prime_cons prime_1186051 (PrimeCertificateTail.factors_prime_cons prime_4463497 (PrimeCertificateTail.factors_prime_cons prime_189315400602183926909222251097 (PrimeCertificateTail.factors_prime_cons prime_424016256666473652734289507851 PrimeCertificateTail.factors_prime_nil)))))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_31828687130226345097944463881396533766429193651030253916189694521162207808802136034115753 : Nat.Prime 31828687130226345097944463881396533766429193651030253916189694521162207808802136034115753 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 295 31828687130226345097944463881396533766429193651030253916189694521162207808802136034115753 3 [(2, 3), (1021, 1), (178871813, 1), (202900583, 1), (2022751667, 1), (19178633189, 1), (2489410480040197066477, 1), (1111785634359752860817033441, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_1021 (PrimeCertificateTail.factors_prime_cons prime_178871813 (PrimeCertificateTail.factors_prime_cons prime_202900583 (PrimeCertificateTail.factors_prime_cons prime_2022751667 (PrimeCertificateTail.factors_prime_cons prime_19178633189 (PrimeCertificateTail.factors_prime_cons prime_2489410480040197066477 (PrimeCertificateTail.factors_prime_cons prime_1111785634359752860817033441 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_63657374260452690195888927762793067532858387302060507832379389042324415617604272068231177 : Nat.Prime 63657374260452690195888927762793067532858387302060507832379389042324415617604272068231177 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 296 63657374260452690195888927762793067532858387302060507832379389042324415617604272068231177 3 [(2, 3), (17, 1), (19602880710043505617, 1), (23877558370585153535255125267231814835993843079185883107034076803873, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_17 (PrimeCertificateTail.factors_prime_cons prime_19602880710043505617 (PrimeCertificateTail.factors_prime_cons prime_23877558370585153535255125267231814835993843079185883107034076803873 PrimeCertificateTail.factors_prime_nil))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_127314748520905380391777855525586135065716774604121015664758778084648831235208544136462583 : Nat.Prime 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462583 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 297 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462583 5 [(2, 1), (31, 1), (147648715897, 1), (40914730849445883852795624306827, 1), (339920732694583095214369270178413114415762119, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_31 (PrimeCertificateTail.factors_prime_cons prime_147648715897 (PrimeCertificateTail.factors_prime_cons prime_40914730849445883852795624306827 (PrimeCertificateTail.factors_prime_cons prime_339920732694583095214369270178413114415762119 PrimeCertificateTail.factors_prime_nil)))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_254629497041810760783555711051172270131433549208242031329517556169297662470417088272924689 : Nat.Prime 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924689 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 298 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924689 11 [(2, 4), (3, 1), (587, 1), (26371, 1), (33403, 1), (13453890779540632945331892129844577, 1), (762551893101410166019390283047520363896913, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_587 (PrimeCertificateTail.factors_prime_cons prime_26371 (PrimeCertificateTail.factors_prime_cons prime_33403 (PrimeCertificateTail.factors_prime_cons prime_13453890779540632945331892129844577 (PrimeCertificateTail.factors_prime_cons prime_762551893101410166019390283047520363896913 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_509258994083621521567111422102344540262867098416484062659035112338595324940834176545850571 : Nat.Prime 509258994083621521567111422102344540262867098416484062659035112338595324940834176545850571 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 299 509258994083621521567111422102344540262867098416484062659035112338595324940834176545850571 2 [(2, 1), (3, 2), (5, 1), (499241387, 1), (27106040623997, 1), (418137898754185052600531485843146464098077679746641270742121903207, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_499241387 (PrimeCertificateTail.factors_prime_cons prime_27106040623997 (PrimeCertificateTail.factors_prime_cons prime_418137898754185052600531485843146464098077679746641270742121903207 PrimeCertificateTail.factors_prime_nil))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_1018517988167243043134222844204689080525734196832968125318070224677190649881668353091699131 : Nat.Prime 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091699131 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 300 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091699131 2 [(2, 1), (3, 1), (5, 1), (3671, 1), (179992321, 1), (2724194600947, 1), (39825743474681339864475827, 1), (473594954758022295575859639536740081949, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_3 (PrimeCertificateTail.factors_prime_cons prime_5 (PrimeCertificateTail.factors_prime_cons prime_3671 (PrimeCertificateTail.factors_prime_cons prime_179992321 (PrimeCertificateTail.factors_prime_cons prime_2724194600947 (PrimeCertificateTail.factors_prime_cons prime_39825743474681339864475827 (PrimeCertificateTail.factors_prime_cons prime_473594954758022295575859639536740081949 PrimeCertificateTail.factors_prime_nil))))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397533 : Nat.Prime 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397533 := by
  apply PrimeCertificateTail.prime_of_lucas_certificate_tail 301 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397533 2 [(2, 2), (59, 1), (2001040872539, 1), (2422045222879, 1), (24489603949143101, 1), (214050360877184182807, 1), (339743192111857639074234611, 1)]
  · exact (PrimeCertificateTail.factors_prime_cons prime_2 (PrimeCertificateTail.factors_prime_cons prime_59 (PrimeCertificateTail.factors_prime_cons prime_2001040872539 (PrimeCertificateTail.factors_prime_cons prime_2422045222879 (PrimeCertificateTail.factors_prime_cons prime_24489603949143101 (PrimeCertificateTail.factors_prime_cons prime_214050360877184182807 (PrimeCertificateTail.factors_prime_cons prime_339743192111857639074234611 PrimeCertificateTail.factors_prime_nil)))))))
  · decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_251 : 1 ≤ OeisA69923.a 251 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 105) (by decide)
  · have hvalue : 2 ^ 251 + 105 = 3618502788666131106986593281521497120414687020801267626233049500247285301353 := by norm_num
    exact hvalue.symm ▸ prime_3618502788666131106986593281521497120414687020801267626233049500247285301353
  · exact le_trans (PrimeCountSieve.prime_count_le 105) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_252 : 1 ≤ OeisA69923.a 252 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 421) (by decide)
  · have hvalue : 2 ^ 252 + 421 = 7237005577332262213973186563042994240829374041602535252466099000494570602917 := by norm_num
    exact hvalue.symm ▸ prime_7237005577332262213973186563042994240829374041602535252466099000494570602917
  · exact le_trans (PrimeCountSieve.prime_count_le 421) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_253 : 1 ≤ OeisA69923.a 253 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 39) (by decide)
  · have hvalue : 2 ^ 253 + 39 = 14474011154664524427946373126085988481658748083205070504932198000989141205031 := by norm_num
    exact hvalue.symm ▸ prime_14474011154664524427946373126085988481658748083205070504932198000989141205031
  · exact le_trans (PrimeCountSieve.prime_count_le 39) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_254 : 1 ≤ OeisA69923.a 254 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 79) (by decide)
  · have hvalue : 2 ^ 254 + 79 = 28948022309329048855892746252171976963317496166410141009864396001978282410063 := by norm_num
    exact hvalue.symm ▸ prime_28948022309329048855892746252171976963317496166410141009864396001978282410063
  · exact le_trans (PrimeCountSieve.prime_count_le 79) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_255 : 1 ≤ OeisA69923.a 255 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 443) (by decide)
  · have hvalue : 2 ^ 255 + 443 = 57896044618658097711785492504343953926634992332820282019728792003956564820411 := by norm_num
    exact hvalue.symm ▸ prime_57896044618658097711785492504343953926634992332820282019728792003956564820411
  · exact le_trans (PrimeCountSieve.prime_count_le 443) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_256 : 1 ≤ OeisA69923.a 256 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 357) (by decide)
  · have hvalue : 2 ^ 256 + 357 = 115792089237316195423570985008687907853269984665640564039457584007913129640293 := by norm_num
    exact hvalue.symm ▸ prime_115792089237316195423570985008687907853269984665640564039457584007913129640293
  · exact le_trans (PrimeCountSieve.prime_count_le 357) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_257 : 1 ≤ OeisA69923.a 257 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 897) (by decide)
  · have hvalue : 2 ^ 257 + 897 = 231584178474632390847141970017375815706539969331281128078915168015826259280769 := by norm_num
    exact hvalue.symm ▸ prime_231584178474632390847141970017375815706539969331281128078915168015826259280769
  · exact le_trans (PrimeCountSieve.prime_count_le 897) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_258 : 1 ≤ OeisA69923.a 258 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 465) (by decide)
  · have hvalue : 2 ^ 258 + 465 = 463168356949264781694283940034751631413079938662562256157830336031652518560209 := by norm_num
    exact hvalue.symm ▸ prime_463168356949264781694283940034751631413079938662562256157830336031652518560209
  · exact le_trans (PrimeCountSieve.prime_count_le 465) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_259 : 1 ≤ OeisA69923.a 259 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 989) (by decide)
  · have hvalue : 2 ^ 259 + 989 = 926336713898529563388567880069503262826159877325124512315660672063305037120477 := by norm_num
    exact hvalue.symm ▸ prime_926336713898529563388567880069503262826159877325124512315660672063305037120477
  · exact le_trans (PrimeCountSieve.prime_count_le 989) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_260 : 1 ≤ OeisA69923.a 260 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 565) (by decide)
  · have hvalue : 2 ^ 260 + 565 = 1852673427797059126777135760139006525652319754650249024631321344126610074239541 := by norm_num
    exact hvalue.symm ▸ prime_1852673427797059126777135760139006525652319754650249024631321344126610074239541
  · exact le_trans (PrimeCountSieve.prime_count_le 565) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_261 : 1 ≤ OeisA69923.a 261 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1011) (by decide)
  · have hvalue : 2 ^ 261 + 1011 = 3705346855594118253554271520278013051304639509300498049262642688253220148478963 := by norm_num
    exact hvalue.symm ▸ prime_3705346855594118253554271520278013051304639509300498049262642688253220148478963
  · exact le_trans (PrimeCountSieve.prime_count_le 1011) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_262 : 1 ≤ OeisA69923.a 262 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 79) (by decide)
  · have hvalue : 2 ^ 262 + 79 = 7410693711188236507108543040556026102609279018600996098525285376506440296955983 := by norm_num
    exact hvalue.symm ▸ prime_7410693711188236507108543040556026102609279018600996098525285376506440296955983
  · exact le_trans (PrimeCountSieve.prime_count_le 79) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_263 : 1 ≤ OeisA69923.a 263 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1643) (by decide)
  · have hvalue : 2 ^ 263 + 1643 = 14821387422376473014217086081112052205218558037201992197050570753012880593913451 := by norm_num
    exact hvalue.symm ▸ prime_14821387422376473014217086081112052205218558037201992197050570753012880593913451
  · exact le_trans (PrimeCountSieve.prime_count_le 1643) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_264 : 1 ≤ OeisA69923.a 264 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 625) (by decide)
  · have hvalue : 2 ^ 264 + 625 = 29642774844752946028434172162224104410437116074403984394101141506025761187824241 := by norm_num
    exact hvalue.symm ▸ prime_29642774844752946028434172162224104410437116074403984394101141506025761187824241
  · exact le_trans (PrimeCountSieve.prime_count_le 625) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_265 : 1 ≤ OeisA69923.a 265 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 77) (by decide)
  · have hvalue : 2 ^ 265 + 77 = 59285549689505892056868344324448208820874232148807968788202283012051522375647309 := by norm_num
    exact hvalue.symm ▸ prime_59285549689505892056868344324448208820874232148807968788202283012051522375647309
  · exact le_trans (PrimeCountSieve.prime_count_le 77) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_266 : 1 ≤ OeisA69923.a 266 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1429) (by decide)
  · have hvalue : 2 ^ 266 + 1429 = 118571099379011784113736688648896417641748464297615937576404566024103044751295893 := by norm_num
    exact hvalue.symm ▸ prime_118571099379011784113736688648896417641748464297615937576404566024103044751295893
  · exact le_trans (PrimeCountSieve.prime_count_le 1429) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_267 : 1 ≤ OeisA69923.a 267 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 309) (by decide)
  · have hvalue : 2 ^ 267 + 309 = 237142198758023568227473377297792835283496928595231875152809132048206089502589237 := by norm_num
    exact hvalue.symm ▸ prime_237142198758023568227473377297792835283496928595231875152809132048206089502589237
  · exact le_trans (PrimeCountSieve.prime_count_le 309) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_268 : 1 ≤ OeisA69923.a 268 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 121) (by decide)
  · have hvalue : 2 ^ 268 + 121 = 474284397516047136454946754595585670566993857190463750305618264096412179005177977 := by norm_num
    exact hvalue.symm ▸ prime_474284397516047136454946754595585670566993857190463750305618264096412179005177977
  · exact le_trans (PrimeCountSieve.prime_count_le 121) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_269 : 1 ≤ OeisA69923.a 269 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 245) (by decide)
  · have hvalue : 2 ^ 269 + 245 = 948568795032094272909893509191171341133987714380927500611236528192824358010355957 := by norm_num
    exact hvalue.symm ▸ prime_948568795032094272909893509191171341133987714380927500611236528192824358010355957
  · exact le_trans (PrimeCountSieve.prime_count_le 245) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_270 : 1 ≤ OeisA69923.a 270 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 133) (by decide)
  · have hvalue : 2 ^ 270 + 133 = 1897137590064188545819787018382342682267975428761855001222473056385648716020711557 := by norm_num
    exact hvalue.symm ▸ prime_1897137590064188545819787018382342682267975428761855001222473056385648716020711557
  · exact le_trans (PrimeCountSieve.prime_count_le 133) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_271 : 1 ≤ OeisA69923.a 271 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1443) (by decide)
  · have hvalue : 2 ^ 271 + 1443 = 3794275180128377091639574036764685364535950857523710002444946112771297432041424291 := by norm_num
    exact hvalue.symm ▸ prime_3794275180128377091639574036764685364535950857523710002444946112771297432041424291
  · exact le_trans (PrimeCountSieve.prime_count_le 1443) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_272 : 1 ≤ OeisA69923.a 272 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 163) (by decide)
  · have hvalue : 2 ^ 272 + 163 = 7588550360256754183279148073529370729071901715047420004889892225542594864082845859 := by norm_num
    exact hvalue.symm ▸ prime_7588550360256754183279148073529370729071901715047420004889892225542594864082845859
  · exact le_trans (PrimeCountSieve.prime_count_le 163) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_273 : 1 ≤ OeisA69923.a 273 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 539) (by decide)
  · have hvalue : 2 ^ 273 + 539 = 15177100720513508366558296147058741458143803430094840009779784451085189728165691931 := by norm_num
    exact hvalue.symm ▸ prime_15177100720513508366558296147058741458143803430094840009779784451085189728165691931
  · exact le_trans (PrimeCountSieve.prime_count_le 539) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_274 : 1 ≤ OeisA69923.a 274 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 63) (by decide)
  · have hvalue : 2 ^ 274 + 63 = 30354201441027016733116592294117482916287606860189680019559568902170379456331382847 := by norm_num
    exact hvalue.symm ▸ prime_30354201441027016733116592294117482916287606860189680019559568902170379456331382847
  · exact le_trans (PrimeCountSieve.prime_count_le 63) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_275 : 1 ≤ OeisA69923.a 275 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 635) (by decide)
  · have hvalue : 2 ^ 275 + 635 = 60708402882054033466233184588234965832575213720379360039119137804340758912662766203 := by norm_num
    exact hvalue.symm ▸ prime_60708402882054033466233184588234965832575213720379360039119137804340758912662766203
  · exact le_trans (PrimeCountSieve.prime_count_le 635) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_276 : 1 ≤ OeisA69923.a 276 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1747) (by decide)
  · have hvalue : 2 ^ 276 + 1747 = 121416805764108066932466369176469931665150427440758720078238275608681517825325532883 := by norm_num
    exact hvalue.symm ▸ prime_121416805764108066932466369176469931665150427440758720078238275608681517825325532883
  · exact le_trans (PrimeCountSieve.prime_count_le 1747) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_277 : 1 ≤ OeisA69923.a 277 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 465) (by decide)
  · have hvalue : 2 ^ 277 + 465 = 242833611528216133864932738352939863330300854881517440156476551217363035650651062737 := by norm_num
    exact hvalue.symm ▸ prime_242833611528216133864932738352939863330300854881517440156476551217363035650651062737
  · exact le_trans (PrimeCountSieve.prime_count_le 465) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_278 : 1 ≤ OeisA69923.a 278 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1269) (by decide)
  · have hvalue : 2 ^ 278 + 1269 = 485667223056432267729865476705879726660601709763034880312953102434726071301302125813 := by norm_num
    exact hvalue.symm ▸ prime_485667223056432267729865476705879726660601709763034880312953102434726071301302125813
  · exact le_trans (PrimeCountSieve.prime_count_le 1269) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_279 : 1 ≤ OeisA69923.a 279 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1031) (by decide)
  · have hvalue : 2 ^ 279 + 1031 = 971334446112864535459730953411759453321203419526069760625906204869452142602604250119 := by norm_num
    exact hvalue.symm ▸ prime_971334446112864535459730953411759453321203419526069760625906204869452142602604250119
  · exact le_trans (PrimeCountSieve.prime_count_le 1031) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_280 : 1 ≤ OeisA69923.a 280 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 651) (by decide)
  · have hvalue : 2 ^ 280 + 651 = 1942668892225729070919461906823518906642406839052139521251812409738904285205208498827 := by norm_num
    exact hvalue.symm ▸ prime_1942668892225729070919461906823518906642406839052139521251812409738904285205208498827
  · exact le_trans (PrimeCountSieve.prime_count_le 651) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_281 : 1 ≤ OeisA69923.a 281 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1667) (by decide)
  · have hvalue : 2 ^ 281 + 1667 = 3885337784451458141838923813647037813284813678104279042503624819477808570410416998019 := by norm_num
    exact hvalue.symm ▸ prime_3885337784451458141838923813647037813284813678104279042503624819477808570410416998019
  · exact le_trans (PrimeCountSieve.prime_count_le 1667) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_282 : 1 ≤ OeisA69923.a 282 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 159) (by decide)
  · have hvalue : 2 ^ 282 + 159 = 7770675568902916283677847627294075626569627356208558085007249638955617140820833992863 := by norm_num
    exact hvalue.symm ▸ prime_7770675568902916283677847627294075626569627356208558085007249638955617140820833992863
  · exact le_trans (PrimeCountSieve.prime_count_le 159) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_283 : 1 ≤ OeisA69923.a 283 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1551) (by decide)
  · have hvalue : 2 ^ 283 + 1551 = 15541351137805832567355695254588151253139254712417116170014499277911234281641667986959 := by norm_num
    exact hvalue.symm ▸ prime_15541351137805832567355695254588151253139254712417116170014499277911234281641667986959
  · exact le_trans (PrimeCountSieve.prime_count_le 1551) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_284 : 1 ≤ OeisA69923.a 284 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 415) (by decide)
  · have hvalue : 2 ^ 284 + 415 = 31082702275611665134711390509176302506278509424834232340028998555822468563283335971231 := by norm_num
    exact hvalue.symm ▸ prime_31082702275611665134711390509176302506278509424834232340028998555822468563283335971231
  · exact le_trans (PrimeCountSieve.prime_count_le 415) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_285 : 1 ≤ OeisA69923.a 285 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1155) (by decide)
  · have hvalue : 2 ^ 285 + 1155 = 62165404551223330269422781018352605012557018849668464680057997111644937126566671942787 := by norm_num
    exact hvalue.symm ▸ prime_62165404551223330269422781018352605012557018849668464680057997111644937126566671942787
  · exact le_trans (PrimeCountSieve.prime_count_le 1155) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_286 : 1 ≤ OeisA69923.a 286 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 345) (by decide)
  · have hvalue : 2 ^ 286 + 345 = 124330809102446660538845562036705210025114037699336929360115994223289874253133343883609 := by norm_num
    exact hvalue.symm ▸ prime_124330809102446660538845562036705210025114037699336929360115994223289874253133343883609
  · exact le_trans (PrimeCountSieve.prime_count_le 345) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_287 : 1 ≤ OeisA69923.a 287 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 65) (by decide)
  · have hvalue : 2 ^ 287 + 65 = 248661618204893321077691124073410420050228075398673858720231988446579748506266687766593 := by norm_num
    exact hvalue.symm ▸ prime_248661618204893321077691124073410420050228075398673858720231988446579748506266687766593
  · exact le_trans (PrimeCountSieve.prime_count_le 65) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_288 : 1 ≤ OeisA69923.a 288 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1137) (by decide)
  · have hvalue : 2 ^ 288 + 1137 = 497323236409786642155382248146820840100456150797347717440463976893159497012533375534193 := by norm_num
    exact hvalue.symm ▸ prime_497323236409786642155382248146820840100456150797347717440463976893159497012533375534193
  · exact le_trans (PrimeCountSieve.prime_count_le 1137) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_289 : 1 ≤ OeisA69923.a 289 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1019) (by decide)
  · have hvalue : 2 ^ 289 + 1019 = 994646472819573284310764496293641680200912301594695434880927953786318994025066751067131 := by norm_num
    exact hvalue.symm ▸ prime_994646472819573284310764496293641680200912301594695434880927953786318994025066751067131
  · exact le_trans (PrimeCountSieve.prime_count_le 1019) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_290 : 1 ≤ OeisA69923.a 290 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 849) (by decide)
  · have hvalue : 2 ^ 290 + 849 = 1989292945639146568621528992587283360401824603189390869761855907572637988050133502133073 := by norm_num
    exact hvalue.symm ▸ prime_1989292945639146568621528992587283360401824603189390869761855907572637988050133502133073
  · exact le_trans (PrimeCountSieve.prime_count_le 849) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_291 : 1 ≤ OeisA69923.a 291 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 653) (by decide)
  · have hvalue : 2 ^ 291 + 653 = 3978585891278293137243057985174566720803649206378781739523711815145275976100267004265101 := by norm_num
    exact hvalue.symm ▸ prime_3978585891278293137243057985174566720803649206378781739523711815145275976100267004265101
  · exact le_trans (PrimeCountSieve.prime_count_le 653) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_292 : 1 ≤ OeisA69923.a 292 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1695) (by decide)
  · have hvalue : 2 ^ 292 + 1695 = 7957171782556586274486115970349133441607298412757563479047423630290551952200534008530591 := by norm_num
    exact hvalue.symm ▸ prime_7957171782556586274486115970349133441607298412757563479047423630290551952200534008530591
  · exact le_trans (PrimeCountSieve.prime_count_le 1695) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_293 : 1 ≤ OeisA69923.a 293 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 741) (by decide)
  · have hvalue : 2 ^ 293 + 741 = 15914343565113172548972231940698266883214596825515126958094847260581103904401068017058533 := by norm_num
    exact hvalue.symm ▸ prime_15914343565113172548972231940698266883214596825515126958094847260581103904401068017058533
  · exact le_trans (PrimeCountSieve.prime_count_le 741) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_294 : 1 ≤ OeisA69923.a 294 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 169) (by decide)
  · have hvalue : 2 ^ 294 + 169 = 31828687130226345097944463881396533766429193651030253916189694521162207808802136034115753 := by norm_num
    exact hvalue.symm ▸ prime_31828687130226345097944463881396533766429193651030253916189694521162207808802136034115753
  · exact le_trans (PrimeCountSieve.prime_count_le 169) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_295 : 1 ≤ OeisA69923.a 295 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 9) (by decide)
  · have hvalue : 2 ^ 295 + 9 = 63657374260452690195888927762793067532858387302060507832379389042324415617604272068231177 := by norm_num
    exact hvalue.symm ▸ prime_63657374260452690195888927762793067532858387302060507832379389042324415617604272068231177
  · exact le_trans (PrimeCountSieve.prime_count_le 9) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_296 : 1 ≤ OeisA69923.a 296 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 247) (by decide)
  · have hvalue : 2 ^ 296 + 247 = 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462583 := by norm_num
    exact hvalue.symm ▸ prime_127314748520905380391777855525586135065716774604121015664758778084648831235208544136462583
  · exact le_trans (PrimeCountSieve.prime_count_le 247) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_297 : 1 ≤ OeisA69923.a 297 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 17) (by decide)
  · have hvalue : 2 ^ 297 + 17 = 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924689 := by norm_num
    exact hvalue.symm ▸ prime_254629497041810760783555711051172270131433549208242031329517556169297662470417088272924689
  · exact le_trans (PrimeCountSieve.prime_count_le 17) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_298 : 1 ≤ OeisA69923.a 298 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 1227) (by decide)
  · have hvalue : 2 ^ 298 + 1227 = 509258994083621521567111422102344540262867098416484062659035112338595324940834176545850571 := by norm_num
    exact hvalue.symm ▸ prime_509258994083621521567111422102344540262867098416484062659035112338595324940834176545850571
  · exact le_trans (PrimeCountSieve.prime_count_le 1227) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_299 : 1 ≤ OeisA69923.a 299 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 443) (by decide)
  · have hvalue : 2 ^ 299 + 443 = 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091699131 := by norm_num
    exact hvalue.symm ▸ prime_1018517988167243043134222844204689080525734196832968125318070224677190649881668353091699131
  · exact le_trans (PrimeCountSieve.prime_count_le 443) (by decide)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem case_300 : 1 ≤ OeisA69923.a 300 := by
  apply PrimeIntervalBridge.lower_bound_of_prime_offset_count (d := 157) (by decide)
  · have hvalue : 2 ^ 300 + 157 = 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397533 := by norm_num
    exact hvalue.symm ▸ prime_2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397533
  · exact le_trans (PrimeCountSieve.prime_count_le 157) (by decide)

theorem verified_from_251_to_300 (n : ℕ) (hn : 251 ≤ n) (hb : n ≤ 300) :
    1 ≤ OeisA69923.a n := by
  interval_cases n
  · exact case_251
  · exact case_252
  · exact case_253
  · exact case_254
  · exact case_255
  · exact case_256
  · exact case_257
  · exact case_258
  · exact case_259
  · exact case_260
  · exact case_261
  · exact case_262
  · exact case_263
  · exact case_264
  · exact case_265
  · exact case_266
  · exact case_267
  · exact case_268
  · exact case_269
  · exact case_270
  · exact case_271
  · exact case_272
  · exact case_273
  · exact case_274
  · exact case_275
  · exact case_276
  · exact case_277
  · exact case_278
  · exact case_279
  · exact case_280
  · exact case_281
  · exact case_282
  · exact case_283
  · exact case_284
  · exact case_285
  · exact case_286
  · exact case_287
  · exact case_288
  · exact case_289
  · exact case_290
  · exact case_291
  · exact case_292
  · exact case_293
  · exact case_294
  · exact case_295
  · exact case_296
  · exact case_297
  · exact case_298
  · exact case_299
  · exact case_300

#print axioms verified_from_251_to_300

theorem verified_available_from_251_to_300 (n : ℕ)
    (hn : n ∈ ({251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300} : Finset ℕ)) : 1 ≤ OeisA69923.a n := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_251
  · exact case_252
  · exact case_253
  · exact case_254
  · exact case_255
  · exact case_256
  · exact case_257
  · exact case_258
  · exact case_259
  · exact case_260
  · exact case_261
  · exact case_262
  · exact case_263
  · exact case_264
  · exact case_265
  · exact case_266
  · exact case_267
  · exact case_268
  · exact case_269
  · exact case_270
  · exact case_271
  · exact case_272
  · exact case_273
  · exact case_274
  · exact case_275
  · exact case_276
  · exact case_277
  · exact case_278
  · exact case_279
  · exact case_280
  · exact case_281
  · exact case_282
  · exact case_283
  · exact case_284
  · exact case_285
  · exact case_286
  · exact case_287
  · exact case_288
  · exact case_289
  · exact case_290
  · exact case_291
  · exact case_292
  · exact case_293
  · exact case_294
  · exact case_295
  · exact case_296
  · exact case_297
  · exact case_298
  · exact case_299
  · exact case_300

#print axioms verified_available_from_251_to_300
end GeneratedPrimeCertificates
