import OMAStatements.S_oeis_a255401
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Tactic

/-!
Shorter certificate prepared by Riccardo Trezzi with OpenAI Codex.
Based on GitHoobar's accepted disproof in PR 39370, using the alternative
witness 39424660041 from our archive. The original disproof credit remains
with GitHoobar. This combines the factorization and rank certificates locally.
-/

open OMA.S_oeis_a255401
open scoped Pointwise

set_option maxRecDepth 12000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a255401.main) := by
  intro h
  let d : Finset ℕ :=
    {1, 3, 13, 39, 241, 723, 3133, 9399, 4194559, 12583677,
     54529267, 163587801, 1010888719, 3032666157, 13141553347, 39424660041}
  have hd : Nat.divisors 39424660041 = d := by
    change Nat.divisors (3 * 13 * 241 * 4194559) = _
    rw [Nat.divisors_mul, Nat.divisors_mul, Nat.divisors_mul,
      (by norm_num : Nat.Prime 3).divisors, (by norm_num : Nat.Prime 13).divisors,
      (by norm_num : Nat.Prime 241).divisors, (by norm_num : Nat.Prime 4194559).divisors]
    decide
  have hp : HasDivisorDigitProperty 39424660041 := by
    unfold HasDivisorDigitProperty
    rw [hd]
    exact ⟨by decide, by decide⟩
  have hc : (Nat.divisors 39424660041).card = 16 := by rw [hd]; decide
  have := h.2.2 ⟨39424660041, hp, hc⟩
  omega
