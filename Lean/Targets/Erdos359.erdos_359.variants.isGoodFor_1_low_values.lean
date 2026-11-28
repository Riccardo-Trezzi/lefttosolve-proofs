import FormalConjectures.ErdosProblems.«359»

/-! The first eight terms follow from finite gap certificates and uniqueness of the next term. -/

-- Shorter proof by @Riccardo-Trezzi. The original proof is retained for comparison.

namespace OMA359

def B (i : ℕ) : ℕ := [1, 2, 4, 5, 8, 10, 14, 15].getD i 0

lemma bounds : ∀ j < 7, B j < B (j + 1) ∧ B (j + 1) ≤ 15 := by decide

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma gaps : ∀ j < 7, ∀ a < 7, ∀ b < 7, a ≤ b → b ≤ j →
    B (j + 1) ≠ ∑ i ∈ Finset.Icc a b, B i := by decide

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma covered : ∀ j < 7, ∀ m < 15, B j < m → m < B (j + 1) →
    ∃ a < 7, ∃ b < 7, a ≤ b ∧ b ≤ j ∧ m = ∑ i ∈ Finset.Icc a b, B i := by decide

lemma step (A : ℕ → ℕ) (hA : Erdos359.IsGoodFor A 1)
    (j : ℕ) (hj : j < 7) (h : ∀ i ≤ j, A i = B i) : A (j + 1) = B (j + 1) := by
  have key a b (hab : Finset.Icc a b ⊆ Finset.Iic j) :
      ∑ i ∈ Finset.Icc a b, A i = ∑ i ∈ Finset.Icc a b, B i :=
    Finset.sum_congr rfl fun i hi => h i (by simpa using hab hi)
  obtain ⟨hlt, hle⟩ := bounds j hj
  apply (hA.2.2 j).unique
  constructor
  · refine ⟨by simpa [h j le_rfl] using hlt, ?_⟩
    intro a b hab
    rw [key a b hab]
    by_cases hba : a ≤ b
    · have hbj : b ≤ j := by simpa using hab (Finset.mem_Icc.mpr ⟨hba, le_rfl⟩)
      exact gaps j hj a (by omega) b (by omega) hba hbj
    · simp [Finset.Icc_eq_empty hba, Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hlt)]
  · intro m ⟨hm, hs⟩
    by_contra! hmB
    obtain ⟨a, _, b, _, hab, hbj, heq⟩ := covered j hj m (by omega)
      (by simpa [h j le_rfl] using hm) hmB
    have hsub : Finset.Icc a b ⊆ Finset.Iic j :=
      Finset.Icc_subset_Iic_self.trans (Finset.Iic_subset_Iic.mpr hbj)
    exact hs a b hsub ((key a b hsub).trans heq.symm).symm

end OMA359

theorem OMA.solution : type_of% @Erdos359.erdos_359.variants.isGoodFor_1_low_values := by
  intro A hA
  have all : ∀ j ≤ 7, A j = OMA359.B j := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj
      cases j with
      | zero => exact hA.1
      | succ j =>
        exact OMA359.step A hA j (by omega)
          (fun i hi => ih i (by omega) (by omega))
  have indices : (Set.Iic 7 : Set ℕ) = {0, 1, 2, 3, 4, 5, 6, 7} := by
    ext i
    simp only [Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [Set.image_congr (s := Set.Iic 7) all, indices]
  simp [Set.image_insert_eq, OMA359.B]

