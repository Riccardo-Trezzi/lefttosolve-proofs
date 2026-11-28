import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

namespace OMA.GapConstruction

/-- The prime of zero-based index `m` is at least `m + 2`. -/
theorem index_add_two_le_nth_prime (m : ℕ) : m + 2 ≤ Nat.nth Nat.Prime m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : Nat.nth Nat.Prime m < Nat.nth Nat.Prime (m + 1) :=
      (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Nat.lt_succ_self m)
    change m + 1 + 2 ≤ Nat.nth Nat.Prime (m + 1)
    omega

/-- The certified length `L` in `factorial_gap` is strictly smaller than the
    interval length in A069923 at the constructed exponent. This scope check
    supplies no prime witness and neither proves nor refutes A069923. -/
theorem factorial_gap_length_bound (L : ℕ) :
    L + 4 ≤ Nat.nth Nat.Prime (((L + 2).factorial + 1) - 1) := by
  simp only [Nat.add_sub_cancel]
  have hfac := Nat.self_le_factorial (L + 2)
  have hprime := index_add_two_le_nth_prime (L + 2).factorial
  omega

theorem factorial_gap_length_lt (L : ℕ) :
    L < Nat.nth Nat.Prime (((L + 2).factorial + 1) - 1) := by
  have := factorial_gap_length_bound L
  omega

end OMA.GapConstruction

#print axioms OMA.GapConstruction.index_add_two_le_nth_prime
#print axioms OMA.GapConstruction.factorial_gap_length_bound
#print axioms OMA.GapConstruction.factorial_gap_length_lt
