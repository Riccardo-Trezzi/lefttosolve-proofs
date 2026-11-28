import FormalConjectures.OEIS.«69923»

namespace PrimeIntervalBridge

theorem lower_bound_of_prime {n q : ℕ} (hn : 0 < n)
    (hq : q.Prime) (hlo : 2 ^ n ≤ q)
    (hhi : q ≤ 2 ^ n + Nat.nth Nat.Prime (n - 1)) :
    1 ≤ OeisA69923.a n := by
  unfold OeisA69923.a
  rw [if_neg (Nat.ne_of_gt hn)]
  exact Finset.one_le_card.mpr ⟨q, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hlo, hhi⟩, hq⟩⟩

theorem lower_bound_of_prime_offset {n d : ℕ} (hn : 0 < n)
    (hq : (2 ^ n + d).Prime) (hd : d ≤ Nat.nth Nat.Prime (n - 1)) :
    1 ≤ OeisA69923.a n := by
  exact lower_bound_of_prime hn hq (Nat.le_add_right _ _) (Nat.add_le_add_left hd _)

theorem lower_bound_of_prime_offset_count {n d : ℕ} (hn : 0 < n)
    (hq : (2 ^ n + d).Prime) (hd : Nat.count Nat.Prime d ≤ n - 1) :
    1 ≤ OeisA69923.a n := by
  apply lower_bound_of_prime_offset hn hq
  exact (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp hd

theorem zero_of_offsets_composite {n : ℕ} (hn : 0 < n)
    (hc : ∀ d ≤ Nat.nth Nat.Prime (n - 1), ¬ (2 ^ n + d).Prime) :
    OeisA69923.a n = 0 := by
  unfold OeisA69923.a
  rw [if_neg (Nat.ne_of_gt hn)]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨hqmem, hprime⟩ := Finset.mem_filter.mp hq
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hqmem
  have hd : q - 2 ^ n ≤ Nat.nth Nat.Prime (n - 1) := by omega
  have heq : 2 ^ n + (q - 2 ^ n) = q := by omega
  exact hc (q - 2 ^ n) hd (heq.symm ▸ hprime)

theorem disproof_of_zero {n : ℕ} (hn : 0 < n) (hz : OeisA69923.a n = 0) :
    ¬ (type_of% @OeisA69923.conjecture) := by
  intro h
  have hp := h n hn
  omega

end PrimeIntervalBridge

#print axioms PrimeIntervalBridge.lower_bound_of_prime
#print axioms PrimeIntervalBridge.lower_bound_of_prime_offset
#print axioms PrimeIntervalBridge.lower_bound_of_prime_offset_count
#print axioms PrimeIntervalBridge.zero_of_offsets_composite
#print axioms PrimeIntervalBridge.disproof_of_zero
