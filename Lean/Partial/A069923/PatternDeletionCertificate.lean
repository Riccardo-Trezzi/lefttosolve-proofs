import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic

/-!
Finite pattern counts after deleting a finite set of integers.
Each deleted integer can affect at most one starting point per shift.
This generic stability statement does not assert a prime in any specific interval.
-/

namespace PatternDeletionCertificate

def occurrences (S H : Finset ℤ) (A : ℤ → Prop) [DecidablePred A] : Finset ℤ :=
  S.filter fun x => ∀ h ∈ H, A (x + h)

def retained (S H D : Finset ℤ) (A : ℤ → Prop) [DecidablePred A] : Finset ℤ :=
  S.filter fun x => ∀ h ∈ H, A (x + h) ∧ x + h ∉ D

def affected (H D : Finset ℤ) : Finset ℤ :=
  H.biUnion fun h => D.image fun m => m - h

theorem retained_subset_occurrences (S H D : Finset ℤ)
    (A : ℤ → Prop) [DecidablePred A] : retained S H D A ⊆ occurrences S H A := by
  intro x hx
  obtain ⟨hxS, hxH⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxS, fun h hh => (hxH h hh).1⟩

theorem lost_subset_affected (S H D : Finset ℤ)
    (A : ℤ → Prop) [DecidablePred A] :
    occurrences S H A \ retained S H D A ⊆ affected H D := by
  intro x hx
  obtain ⟨hxC, hxNot⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hxS, hxH⟩ := Finset.mem_filter.mp hxC
  by_cases ha : x ∈ affected H D
  · exact ha
  · exfalso
    apply hxNot
    apply Finset.mem_filter.mpr
    refine ⟨hxS, ?_⟩
    intro h hh
    refine ⟨hxH h hh, ?_⟩
    intro hm
    apply ha
    apply Finset.mem_biUnion.mpr
    refine ⟨h, hh, ?_⟩
    exact Finset.mem_image.mpr ⟨x + h, hm, by simp⟩

theorem affected_card_le (H D : Finset ℤ) :
    (affected H D).card ≤ H.card * D.card := by
  unfold affected
  exact Finset.card_biUnion_le_card_mul H (fun h => D.image fun m => m - h)
    D.card (fun _ _ => Finset.card_image_le)

theorem retained_card_le (S H D : Finset ℤ)
    (A : ℤ → Prop) [DecidablePred A] :
    (retained S H D A).card ≤ (occurrences S H A).card := by
  exact Finset.card_le_card (retained_subset_occurrences S H D A)

theorem occurrences_card_le_retained_add (S H D : Finset ℤ)
    (A : ℤ → Prop) [DecidablePred A] :
    (occurrences S H A).card ≤ (retained S H D A).card + H.card * D.card := by
  have hloss : (occurrences S H A \ retained S H D A).card ≤ H.card * D.card :=
    (Finset.card_le_card (lost_subset_affected S H D A)).trans (affected_card_le H D)
  calc
    (occurrences S H A).card ≤
        (occurrences S H A \ retained S H D A).card + (retained S H D A).card :=
      Finset.card_le_card_sdiff_add_card
    _ ≤ H.card * D.card + (retained S H D A).card := Nat.add_le_add_right hloss _
    _ = (retained S H D A).card + H.card * D.card := Nat.add_comm _ _

theorem pattern_deletion_card_bounds (S H D : Finset ℤ)
    (A : ℤ → Prop) [DecidablePred A] :
    (S.filter (fun x => ∀ h ∈ H, A (x + h) ∧ x + h ∉ D)).card ≤
        (S.filter (fun x => ∀ h ∈ H, A (x + h))).card ∧
    (S.filter (fun x => ∀ h ∈ H, A (x + h))).card ≤
        (S.filter (fun x => ∀ h ∈ H, A (x + h) ∧ x + h ∉ D)).card +
          H.card * D.card := by
  exact ⟨retained_card_le S H D A, occurrences_card_le_retained_add S H D A⟩

#print axioms lost_subset_affected
#print axioms affected_card_le
#print axioms retained_card_le
#print axioms occurrences_card_le_retained_add
#print axioms pattern_deletion_card_bounds

end PatternDeletionCertificate
