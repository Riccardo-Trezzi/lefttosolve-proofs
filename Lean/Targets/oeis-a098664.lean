import OMAStatements.S_oeis_a098664


open OMA.S_oeis_a098664

lemma a_even (k : ℕ) :
    a (2 * k) = ((2 * k).factorial : ℚ) * 2 ^ (2 * k) / (k.factorial : ℚ) ^ 2 := by
  have he : Even (2 * k) := ⟨k, by omega⟩
  have ho : ¬ Odd (2 * k) := Nat.not_odd_iff_even.mpr he
  have hd : 2 * k / 2 = k := by omega
  simp only [a, i0, i1, if_pos he, if_neg ho, hd, zero_div, add_zero]
  ring

lemma a_odd (k : ℕ) :
    a (2 * k + 1) = ((2 * k + 1).factorial : ℚ) * 2 ^ (2 * k) /
      ((k.factorial : ℚ) * ((k + 1).factorial : ℚ)) := by
  have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
  have he : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr ho
  have hd : (2 * k + 1 - 1) / 2 = k := by omega
  have hd' : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  simp only [a, i0, i1, if_neg he, if_pos ho, hd, hd', zero_add, pow_succ]
  ring


lemma a_even_next (k : ℕ) : a (2 * k + 2) = 8 * a (2 * k + 1) := by
  rw [show 2 * k + 2 = 2 * (k + 1) by omega, a_even, a_odd]
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  simp only [Nat.mul_add, Nat.mul_one, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_succ]
  field_simp
  ring

lemma a_odd_next (k : ℕ) : ((k : ℚ) + 1) * a (2 * k + 1) =
    (2 * (k : ℚ) + 1) * a (2 * k) := by
  rw [a_odd, a_even]
  have hf : (k.factorial : ℚ) ≠ 0 := by positivity
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_ofNat]
  field_simp



theorem recurrence_of_adjacent (a : ℕ → ℚ)
    (he : ∀ k : ℕ, a (2 * k + 2) = 8 * a (2 * k + 1))
    (ho : ∀ k : ℕ, ((k : ℚ) + 1) * a (2 * k + 1) =
      (2 * (k : ℚ) + 1) * a (2 * k)) :
    ∀ n : ℕ, 3 ≤ n →
      ((n : ℚ) + 1) * a n + 8 * ((n : ℚ) - 1) * a (n - 1) -
        16 * (n : ℚ) * a (n - 2) + 128 * (2 - (n : ℚ)) * a (n - 3) = 0 := by
  intro n hn
  let k := (n - 3) / 2
  have cases : n = 2 * k + 3 ∨ n = 2 * k + 4 := by
    dsimp [k]
    omega
  have hodd := ho k
  have hodd' := ho (k + 1)
  have heven := he k
  have heven' := he (k + 1)
  norm_num [Nat.mul_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hodd' heven'
  rcases cases with hn3 | hn4
  · rw [hn3]
    have h1 : 2 * k + 3 - 1 = 2 * k + 2 := by omega
    have h2 : 2 * k + 3 - 2 = 2 * k + 1 := by omega
    have h3 : 2 * k + 3 - 3 = 2 * k := by omega
    rw [h1, h2, h3]
    push_cast
    rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega] at hodd'
    rw [heven] at hodd' ⊢
    nlinarith
  · rw [hn4]
    have h1 : 2 * k + 4 - 1 = 2 * k + 3 := by omega
    have h2 : 2 * k + 4 - 2 = 2 * k + 2 := by omega
    have h3 : 2 * k + 4 - 3 = 2 * k + 1 := by omega
    rw [h1, h2, h3]
    push_cast
    rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega] at hodd' heven'
    rw [show 2 * k + 2 + 2 = 2 * k + 4 by omega] at heven'
    rw [heven', heven]
    rw [heven] at hodd'
    nlinarith

theorem OMA.solution : type_of% @OMA.S_oeis_a098664.main := by
  exact recurrence_of_adjacent a a_even_next a_odd_next
