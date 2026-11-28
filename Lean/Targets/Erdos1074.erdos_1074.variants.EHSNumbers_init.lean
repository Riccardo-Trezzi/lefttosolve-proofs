import FormalConjectures.ErdosProblems.«1074»
/-! The first seven EHS numbers by prime factors and predecessor counts. -/
-- Credit: @Riccardo-Trezzi
-- Based on the published first-element proof by @Slayzkami.
open Nat Erdos1074

lemma absent_of (m : ℕ) (L : List ℕ) (hprod : m ! + 1 = L.prod)
    (hL : ∀ q ∈ L, q.Prime ∧ q % m = 1 % m) : m ∉ EHSNumbers := by
  rintro ⟨_, p, hp, hne, hd⟩
  rw [hprod] at hd
  obtain ⟨q, hq, hpq⟩ := hp.prime.dvd_prod_iff.mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (hL q hq).1).mp hpq
  exact hne (hL p hq).2

lemma absent : ∀ m ∈ ({0,1,2,3,4,5,6,7,10,11,12} : Finset ℕ), m ∉ EHSNumbers := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [EHSNumbers]
  · rintro ⟨_, p, _, h, _⟩
    exact h (Nat.mod_one p)
  · apply absent_of 2 [3] <;> norm_num [Nat.factorial]
  · apply absent_of 3 [7] <;> norm_num [Nat.factorial]
  · apply absent_of 4 [5,5] <;> norm_num [Nat.factorial]
  · apply absent_of 5 [11,11] <;> norm_num [Nat.factorial]
  · apply absent_of 6 [7,103] <;> norm_num [Nat.factorial]
  · apply absent_of 7 [71,71] <;> norm_num [Nat.factorial]
  · apply absent_of 10 [11,329891] <;> norm_num [Nat.factorial]
  · apply absent_of 11 [39916801] <;> norm_num [Nat.factorial]
  · apply absent_of 12 [13,13,2834329] <;> norm_num [Nat.factorial]

lemma present : ∀ m ∈ ({8,9,13,14,15,16,17} : Finset ℕ), m ∈ EHSNumbers := by
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨by norm_num, ?_⟩
  · exact ⟨61, by norm_num, by decide, by decide⟩
  · exact ⟨71, by norm_num, by decide, by decide⟩
  · exact ⟨83, by norm_num, by decide, by decide⟩
  · exact ⟨23, by norm_num, by decide, by decide⟩
  · exact ⟨59, by norm_num, by decide, by decide⟩
  · exact ⟨61, by norm_num, by decide, by decide⟩
  · exact ⟨661, by norm_num, by decide, by decide⟩

lemma table (m : ℕ) (hm : m < 18) : m ∈ EHSNumbers ↔ m ∈ ({8,9,13,14,15,16,17} : Finset ℕ) := by
  constructor
  · intro h
    by_contra hn
    exact absent m (by simp only [Finset.mem_insert, Finset.mem_singleton] at *; omega) h
  · exact present m

theorem OMA.solution : type_of% @Erdos1074.erdos_1074.variants.EHSNumbers_init := by
  classical
  let v : Fin 7 → ℕ := ![8,9,13,14,15,16,17]
  let P : ℕ → Prop := (· ∈ ({8,9,13,14,15,16,17} : Finset ℕ))
  have cert : ∀ i : Fin 7, v i < 18 ∧ P (v i) ∧ count P (v i) = i := by decide
  let : DecidablePred EHSNumbers := Classical.decPred _
  have values (i : Fin 7) : nth EHSNumbers i = v i := by
    have hc : count EHSNumbers (v i) = count P (v i) := by
      rw [count_eq_card_filter_range EHSNumbers, count_eq_card_filter_range P]
      congr 1
      exact Finset.filter_congr fun x hx => table x
        (lt_trans (Finset.mem_range.mp hx) (cert i).1)
    rw [← (cert i).2.2, ← hc]
    exact nth_count (present (v i) (cert i).2.1)
  have hi : Set.Icc (0 : ℕ) 6 = {0,1,2,3,4,5,6} := by ext; simp; omega
  rw [hi]
  simp only [Set.image_insert_eq, Set.image_singleton]
  exact congrArg (fun f : Fin 7 → ℕ => ({f 0,f 1,f 2,f 3,f 4,f 5,f 6} : Set ℕ))
    (funext values)
