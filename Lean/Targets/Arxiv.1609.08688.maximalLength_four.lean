import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples

/-! The upper bound uses a kernel checked finite search over the 64 triples.
An explicit eight term sequence attains it. Based on @Genbox's proof. -/

-- Problem: The length of an $s$-increasing sequence of $r$-tuples — maximalLength four
-- Upstream: formal-conjectures FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean:155 (declaration Arxiv.«1609.08688».maximalLength_four)
-- Credit: @Riccardo-Trezzi
-- Based on the finite enumeration proof by @Genbox. Bounds for the explicit
-- witness and coordinate membership are checked uniformly.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMAMaxLen4Aux

open Arxiv.«1609.08688»

def lt2b (a b : ℕ × ℕ × ℕ) : Bool :=
  (decide (a.1 < b.1) && decide (a.2.1 < b.2.1)) || (decide (a.1 < b.1) && decide (a.2.2 < b.2.2)) ||
    (decide (a.2.1 < b.2.1) && decide (a.2.2 < b.2.2))

def noSeq : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | 0, _ => false
  | k + 1, c => c.all (fun b => noSeq k (c.filter (fun x => lt2b b x)))

def L4 : List ℕ := [1, 2, 3, 4]

def allT : List (ℕ × ℕ × ℕ) :=
  L4.flatMap (fun x => L4.flatMap (fun y => L4.map (fun z => (x, y, z))))

lemma noSeq_spec : ∀ (s : List (ℕ × ℕ × ℕ)) (k : ℕ) (c : List (ℕ × ℕ × ℕ)),
    noSeq k c = true → s.Pairwise (fun a b => lt2b a b = true) → (∀ a ∈ s, a ∈ c) →
    s.length < k := by
  intro s
  induction s with
  | nil =>
    intro k c h _ _
    cases k with
    | zero => simp [noSeq] at h
    | succ k => simp
  | cons a t ih =>
    intro k c h hp hs
    cases k with
    | zero => simp [noSeq] at h
    | succ k =>
      simp only [noSeq, List.all_eq_true] at h
      have ha : a ∈ c := hs a (by simp)
      have h1 := h a ha
      rw [List.pairwise_cons] at hp
      have := ih k _ h1 hp.2 (fun x hx => by
        rw [List.mem_filter]
        exact ⟨hs x (by simp [hx]), hp.1 x hx⟩)
      simp
      omega

set_option maxHeartbeats 2000000 in
lemma noSeq_nine : noSeq 9 allT = true := by
  rw [noSeq]
  simp [allT, L4]
  repeat' apply And.intro
  all_goals decide +kernel

def f (a : Fin 3 → ℕ) : ℕ × ℕ × ℕ := (a 0, a 1, a 2)

lemma lt2b_of (a b : Fin 3 → ℕ) (h : lt₂ a b) : lt2b (f a) (f b) = true := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  simp only [lt2b, f, Bool.or_eq_true, Bool.and_eq_true]
  fin_cases i <;> fin_cases j <;> simp_all

lemma mem_allT (a : Fin 3 → ℕ) (h : Set.range a ⊆ Set.Icc 1 4) : f a ∈ allT := by
  have m : ∀ x : ℕ, 1 ≤ x → x ≤ 4 → x ∈ L4 := by
    intro x hx1 hx2
    simp only [L4, List.mem_cons, List.not_mem_nil, or_false]
    omega
  simp only [allT, f, List.mem_flatMap, List.mem_map]
  have ha (i) := m (a i) (h ⟨i, rfl⟩).1 (h ⟨i, rfl⟩).2
  exact ⟨a 0, ha 0, a 1, ha 1, a 2, ha 2, rfl⟩

lemma len_le (s : List (Fin 3 → ℕ)) (hr : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 4)
    (hs : IsIncreasing₂ s) : s.length ≤ 8 := by
  have := noSeq_spec (s.map f) 9 allT noSeq_nine
    (by
      rw [List.pairwise_map]
      exact hs.imp (fun {a b} h => lt2b_of a b h))
    (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact mem_allT a (hr a ha))
  simp at this
  omega

def ex : List (Fin 3 → ℕ) :=
  [![1, 1, 1], ![1, 2, 2], ![2, 1, 3], ![2, 2, 4], ![3, 3, 1], ![3, 4, 2], ![4, 3, 3], ![4, 4, 4]]

lemma ex_inc : IsIncreasing₂ ex := by
  unfold IsIncreasing₂ ex lt₂
  decide

lemma ex_range : ∀ a ∈ ex, Set.range a ⊆ Set.Icc 1 4 := by
  simp [ex, Set.range_subset_iff, Set.mem_Icc, Fin.forall_fin_succ]

lemma main : maximalLength 4 = 8 := by
  unfold maximalLength
  apply IsGreatest.csSup_eq
  refine ⟨⟨ex, ex_range, ex_inc, rfl⟩, ?_⟩
  rintro _ ⟨s, hr, hs, rfl⟩
  exact len_le s hr hs

end OMAMaxLen4Aux

theorem OMA.solution : type_of% @Arxiv.«1609.08688».maximalLength_four :=
  OMAMaxLen4Aux.main

