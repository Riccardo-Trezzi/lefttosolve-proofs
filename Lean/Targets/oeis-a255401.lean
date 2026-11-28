import OMAStatements.S_oeis_a255401
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

namespace A255401Certificate

def witness : ℕ := 39424660041

def witnessDivisors : Finset ℕ :=
  {1, 3, 13, 39, 241, 723, 3133, 9399, 4194559, 12583677,
    54529267, 163587801, 1010888719, 3032666157, 13141553347, 39424660041}

theorem prime_factors : Nat.Prime 3 ∧ Nat.Prime 13 ∧
    Nat.Prime 241 ∧ Nat.Prime 4194559 := by norm_num

theorem factorization : witness = 3 * 13 * 241 * 4194559 := by norm_num [witness]

theorem card_divisors : witness.divisors.card = 16 := by
  rw [factorization]
  rw [(show Nat.Coprime (3 * 13 * 241) 4194559 by norm_num).card_divisors_mul]
  rw [(show Nat.Coprime (3 * 13) 241 by norm_num).card_divisors_mul]
  rw [(show Nat.Coprime 3 13 by norm_num).card_divisors_mul]
  rw [prime_factors.1.divisors, prime_factors.2.1.divisors,
    prime_factors.2.2.1.divisors, prime_factors.2.2.2.divisors]
  norm_num

theorem list_card : witnessDivisors.card = 16 := by decide

theorem divisors_subset : witnessDivisors ⊆ witness.divisors := by
  intro d hd
  simp only [witnessDivisors, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Nat.mem_divisors, witness]

theorem exact_divisors : witness.divisors = witnessDivisors := by
  symm
  apply Finset.eq_of_subset_of_card_le divisors_subset
  rw [card_divisors, list_card]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem finite_digit_rank_certificate :
    ∀ d ∈ witnessDivisors, (Nat.digits 2 d).count 1 =
      (witnessDivisors.filter fun e => e ≤ d).card := by decide

theorem witness_property : OMA.S_oeis_a255401.HasDivisorDigitProperty witness := by
  constructor
  · norm_num [witness]
  · rw [exact_divisors]
    exact finite_digit_rank_certificate

theorem max_eight_false :
    ¬ IsGreatest {k : ℕ | ∃ m : ℕ, OMA.S_oeis_a255401.HasDivisorDigitProperty m ∧
      m.divisors.card = k} 8 := by
  intro h
  have h16 : 16 ≤ 8 := h.2 ⟨witness, witness_property, card_divisors⟩
  omega

end A255401Certificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a255401.main) := by
  intro h
  exact A255401Certificate.max_eight_false h.2

#print axioms OMA.disproof
#print axioms A255401Certificate.witness_property
