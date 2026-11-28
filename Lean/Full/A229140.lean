import Std

/-!
Ralf Stephan's A229140 distinctness conjecture, expressed on represented values.
Research by Riccardo Trezzi with OpenAI Codex, 29 November 2026.
The witness 628, 673 was independently reconstructed in the supplied files.
It was already published by trureturing, which is credited in Notes/A229140.md.
This module does not use the registry's Nat.nth indexing definition.
-/

namespace A229140

def IsLeastCoord (m k : Nat) : Prop :=
  (∃ l : Nat, k ^ 2 + l ^ 2 = m) ∧
  ∀ x : Nat, x < k → ∀ y : Nat, x ^ 2 + y ^ 2 ≠ m

def conjecture : Prop :=
  ∀ L R : Nat, L < R → IsLeastCoord L 0 → IsLeastCoord R 0 →
    (∀ m : Nat, L < m → m < R → ¬ IsLeastCoord m 0) →
    ∀ m₁ m₂ k₁ k₂ : Nat,
      L < m₁ → m₁ < m₂ → m₂ < R →
      IsLeastCoord m₁ k₁ → IsLeastCoord m₂ k₂ → k₁ ≠ k₂

theorem zero_iff_square (m : Nat) : IsLeastCoord m 0 ↔ ∃ l : Nat, l ^ 2 = m := by
  constructor
  · rintro ⟨⟨l, hl⟩, _⟩
    exact ⟨l, by simpa using hl⟩
  · rintro ⟨l, hl⟩
    refine ⟨⟨l, by simpa using hl⟩, ?_⟩
    intro x hx
    omega

private theorem coordinate_bound {m x y : Nat} (hm : m < 674)
    (heq : x ^ 2 + y ^ 2 = m) : y < 27 := by
  by_cases hy : y < 27
  · exact hy
  have h27 : 27 ≤ y := by omega
  have hs : 27 * 27 ≤ y * y := Nat.mul_le_mul h27 h27
  simp only [Nat.pow_two] at heq
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem least_628 : IsLeastCoord 628 12 := by
  refine ⟨⟨22, by decide⟩, ?_⟩
  intro x hx y heq
  have hy := coordinate_bound (by decide : 628 < 674) heq
  have finite_check : ∀ a : Fin 12, ∀ b : Fin 27,
      a.val ^ 2 + b.val ^ 2 ≠ 628 := by decide +kernel
  exact finite_check ⟨x, hx⟩ ⟨y, hy⟩ heq

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem least_673 : IsLeastCoord 673 12 := by
  refine ⟨⟨23, by decide⟩, ?_⟩
  intro x hx y heq
  have hy := coordinate_bound (by decide : 673 < 674) heq
  have finite_check : ∀ a : Fin 12, ∀ b : Fin 27,
      a.val ^ 2 + b.val ^ 2 ≠ 673 := by decide +kernel
  exact finite_check ⟨x, hx⟩ ⟨y, hy⟩ heq

theorem consecutive_zeros :
    IsLeastCoord 625 0 ∧ IsLeastCoord 676 0 ∧
      ∀ m : Nat, 625 < m → m < 676 → ¬ IsLeastCoord m 0 := by
  refine ⟨(zero_iff_square 625).mpr ⟨25, by decide⟩,
    (zero_iff_square 676).mpr ⟨26, by decide⟩, ?_⟩
  intro m hlo hhi hm
  obtain ⟨y, hy⟩ := (zero_iff_square m).mp hm
  by_cases h : y ≤ 25
  · have hs := Nat.mul_le_mul h h
    simp only [Nat.pow_two] at hy
    omega
  · have h26 : 26 ≤ y := by omega
    have hs := Nat.mul_le_mul h26 h26
    simp only [Nat.pow_two] at hy
    omega

theorem disproof : ¬ conjecture := by
  intro h
  exact h 625 676 (by decide) consecutive_zeros.1 consecutive_zeros.2.1
    consecutive_zeros.2.2 628 673 12 12 (by decide) (by decide) (by decide)
    least_628 least_673 rfl

end A229140

#print axioms A229140.zero_iff_square
#print axioms A229140.least_628
#print axioms A229140.least_673
#print axioms A229140.consecutive_zeros
#print axioms A229140.disproof
