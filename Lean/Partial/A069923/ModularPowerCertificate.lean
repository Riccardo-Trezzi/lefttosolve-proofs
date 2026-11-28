import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

namespace PrimeCertificate

def modularPower (a e m : ℕ) : ℕ :=
  if he : e = 0 then 1 % m
  else
    let r := modularPower a (e / 2) m
    if e % 2 = 0 then (r * r) % m else (r * r * a) % m
termination_by e
decreasing_by omega

theorem modularPower_lt (a e m : ℕ) (hm : 0 < m) : modularPower a e m < m := by
  rw [modularPower]
  split
  · exact Nat.mod_lt _ hm
  · split <;> exact Nat.mod_lt _ hm

theorem modularPower_cast (a e m : ℕ) :
    (modularPower a e m : ZMod m) = (a : ZMod m) ^ e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [modularPower]
    split_ifs with he hpar
    · subst e
      simp
    · have hlt : e / 2 < e := by omega
      have hr := ih (e / 2) hlt
      have heq : e = e / 2 * 2 := by omega
      simp only [Nat.cast_mul, ZMod.natCast_mod, hr]
      conv_rhs => rw [heq, pow_mul, pow_two]
    · have hlt : e / 2 < e := by omega
      have hr := ih (e / 2) hlt
      have heq : e = e / 2 * 2 + 1 := by omega
      simp only [Nat.cast_mul, ZMod.natCast_mod, hr]
      conv_rhs => rw [heq, pow_add, pow_mul, pow_two, pow_one]

theorem pow_eq_one_of_certificate (a e m : ℕ)
    (h : modularPower a e m = 1) : (a : ZMod m) ^ e = 1 := by
  rw [← modularPower_cast, h]
  simp

theorem pow_ne_one_of_certificate (a e m : ℕ) (hm : 1 < m)
    (h : modularPower a e m ≠ 1) : (a : ZMod m) ^ e ≠ 1 := by
  intro heq
  have hv := congrArg ZMod.val heq
  rw [← modularPower_cast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (modularPower_lt a e m (by omega)),
    ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm] at hv
  exact h hv

def modularPowerFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let r := modularPowerFuel fuel a (e / 2) m
      if e % 2 = 0 then (r * r) % m else (r * r * a) % m

theorem modularPowerFuel_eq (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    modularPowerFuel fuel a e m = modularPower a e m := by
  induction fuel generalizing e with
  | zero =>
    have heq : e = 0 := by simpa using he
    subst e
    simp [modularPowerFuel, modularPower]
  | succ fuel ih =>
    have hsmall : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    rw [modularPowerFuel]
    conv_rhs => rw [modularPower]
    split_ifs <;> simp only [ih (e / 2) hsmall]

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

theorem prime_of_lucas_certificate (p a : ℕ) (factors : List (ℕ × ℕ))
    (hp : 1 < p)
    (hprod : factorProduct factors = p - 1)
    (hf : ∀ f ∈ factors, f.1.Prime)
    (hpow : modularPower a (p - 1) p = 1)
    (hsub : ∀ f ∈ factors, modularPower a ((p - 1) / f.1) p ≠ 1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · exact pow_eq_one_of_certificate a (p - 1) p hpow
  · intro q hq hdiv
    obtain ⟨f, hmem, heq⟩ := prime_mem_of_dvd_factorProduct hq factors hf
      (hprod.symm ▸ hdiv)
    rw [heq]
    exact pow_ne_one_of_certificate a ((p - 1) / f.1) p hp (hsub f hmem)

theorem prime_of_lucas_certificate_fast (fuel p a : ℕ) (factors : List (ℕ × ℕ))
    (hp : 1 < p)
    (hprod : factorProduct factors = p - 1)
    (hf : ∀ f ∈ factors, f.1.Prime)
    (hbound : p - 1 < 2 ^ fuel)
    (hpow : modularPowerFuel fuel a (p - 1) p = 1)
    (hsub : ∀ f ∈ factors, modularPowerFuel fuel a ((p - 1) / f.1) p ≠ 1) :
    p.Prime := by
  apply prime_of_lucas_certificate p a factors hp hprod hf
  · rwa [modularPowerFuel_eq fuel a (p - 1) p hbound] at hpow
  · intro f hmem
    have hsmall : (p - 1) / f.1 < 2 ^ fuel :=
      lt_of_le_of_lt (Nat.div_le_self _ _) hbound
    have hsub' := hsub f hmem
    rwa [modularPowerFuel_eq fuel a ((p - 1) / f.1) p hsmall] at hsub'

end PrimeCertificate

#print axioms PrimeCertificate.modularPower_cast
#print axioms PrimeCertificate.pow_eq_one_of_certificate
#print axioms PrimeCertificate.pow_ne_one_of_certificate
#print axioms PrimeCertificate.prime_of_lucas_certificate
#print axioms PrimeCertificate.prime_of_lucas_certificate_fast
