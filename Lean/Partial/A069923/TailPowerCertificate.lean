import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-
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

#print axioms powerAcc_cast
#print axioms prime_of_lucas_certificate_tail

end PrimeCertificateTail
