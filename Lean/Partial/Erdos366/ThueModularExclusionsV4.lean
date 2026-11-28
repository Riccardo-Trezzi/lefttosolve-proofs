import Mathlib.Tactic

namespace Erdos366ThueLocal

theorem residue_obstruction (m : ℕ) [NeZero m] (A B C D rhs : ℤ)
    (h : ∀ u v : ZMod m,
      (A : ZMod m) * u ^ 3 + B * u ^ 2 * v + C * u * v ^ 2 + D * v ^ 3 ≠ rhs) :
    ¬ ∃ u v : ℤ, A * u ^ 3 + B * u ^ 2 * v + C * u * v ^ 2 + D * v ^ 3 = rhs := by
  rintro ⟨u, v, he⟩
  apply h (u : ZMod m) (v : ZMod m)
  have hz := congrArg (fun z : ℤ => (z : ZMod m)) he
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow] using hz

theorem B4703_form2 :
    ¬ ∃ u v : ℤ, 47 * u ^ 3 + 582 * u ^ 2 * v + (-1200) * u * v ^ 2 +
      (-1551) * v ^ 3 = 1 := by
  exact residue_obstruction 9 47 582 (-1200) (-1551) 1 (by decide)

theorem B4703_form3 :
    ¬ ∃ u v : ℤ, 47 * u ^ 3 + (-582) * u ^ 2 * v + (-1200) * u * v ^ 2 +
      1551 * v ^ 3 = 1 := by
  exact residue_obstruction 9 47 (-582) (-1200) 1551 1 (by decide)

theorem B4727_form2 :
    ¬ ∃ u v : ℤ, (-7) * u ^ 3 + (-975) * u ^ 2 * v + (-699) * u * v ^ 2 +
      662 * v ^ 3 = 1 := by
  exact residue_obstruction 9 (-7) (-975) (-699) 662 1 (by decide)

theorem B4727_form3 :
    ¬ ∃ u v : ℤ, (-7) * u ^ 3 + 954 * u ^ 2 * v + 1230 * u * v ^ 2 +
      (-393) * v ^ 3 = 1 := by
  exact residue_obstruction 9 (-7) 954 1230 (-393) 1 (by decide)

end Erdos366ThueLocal

#print axioms Erdos366ThueLocal.B4703_form2
#print axioms Erdos366ThueLocal.B4703_form3
#print axioms Erdos366ThueLocal.B4727_form2
#print axioms Erdos366ThueLocal.B4727_form3
