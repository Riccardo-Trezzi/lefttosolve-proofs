import FormalConjectures.ErdosProblems.«1074»

/-! The first six Pillai primes follow from bounded witnesses and their predecessor counts. -/

-- Shorter proof by @Riccardo-Trezzi, based on the original proof by @Slayzkami.

open Nat Erdos1074

def OMA.boundedPillai (n : ℕ) : Prop :=
  n.Prime ∧ ∃ m < n, 1 ≤ m ∧ ¬ n % m = 1 % m ∧ n ∣ m ! + 1

instance (n : ℕ) : Decidable (OMA.boundedPillai n) := inferInstanceAs
  (Decidable (n.Prime ∧ ∃ m < n, 1 ≤ m ∧ ¬ n % m = 1 % m ∧ n ∣ m ! + 1))

lemma OMA.pillai_eq : PillaiPrimes = OMA.boundedPillai := by
  funext n
  apply propext
  constructor
  · rintro ⟨hp, m, hm, hne, hd⟩
    refine ⟨hp, m, ?_, hm, hne, hd⟩
    by_contra h
    exact hp.ne_one (Nat.dvd_one.mp
      ((Nat.dvd_add_right (Nat.dvd_factorial hp.pos (by omega))).mp hd))
  · rintro ⟨hp, m, _, hm, hne, hd⟩
    exact ⟨hp, m, hm, hne, hd⟩

set_option maxRecDepth 100000 in
lemma OMA.pillai_values (i : Fin 6) :
    nth OMA.boundedPillai i = (![23, 29, 59, 61, 67, 71] : Fin 6 → ℕ) i := by
  have h : ∀ i : Fin 6,
      OMA.boundedPillai ((![23, 29, 59, 61, 67, 71] : Fin 6 → ℕ) i) ∧
      count OMA.boundedPillai ((![23, 29, 59, 61, 67, 71] : Fin 6 → ℕ) i) = i := by
    decide
  rw [← (h i).2]
  exact nth_count (h i).1

theorem OMA.solution : type_of% @Erdos1074.erdos_1074.variants.PillaiPrimes_init := by
  rw [OMA.pillai_eq]
  have h : Set.Icc (0 : ℕ) 5 = {0, 1, 2, 3, 4, 5} := by ext; simp; omega
  rw [h]
  simp only [Set.image_insert_eq, Set.image_singleton]
  exact congrArg (fun f : Fin 6 → ℕ => ({f 0, f 1, f 2, f 3, f 4, f 5} : Set ℕ))
    (funext OMA.pillai_values)

