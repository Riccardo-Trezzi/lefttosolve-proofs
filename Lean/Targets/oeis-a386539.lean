import OMAStatements.S_oeis_a386539
import Mathlib.Tactic.NormNum

open OMA.S_oeis_a386539

namespace EllipseCounterexample

def vertices : List Point :=
  [(-3, -1), (-2, -2), (3, -2), (4, -1),
   (4, 1), (2, 3), (-1, 3), (-3, 1)]

theorem inEllipse (p : Point) (hp : p ∈ vertices) :
    (3 : ℝ)^2 * ((p.1 : ℝ) - 1/2)^2 +
    (4 : ℝ)^2 * ((p.2 : ℝ) - 1/4)^2 ≤ (4 : ℝ)^2 * 3^2 := by
  simp [vertices] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem shiftedArea : area2 vertices = 60 := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem centeredArea : area2 (centered 4 3) = 56 := by
  decide +kernel

end EllipseCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a386539.main) := by
  intro h
  have impossible := h 4 3 (by decide) (by decide) (1/2) (1/4)
    EllipseCounterexample.vertices EllipseCounterexample.inEllipse
  rw [EllipseCounterexample.shiftedArea, EllipseCounterexample.centeredArea] at impossible
  norm_num at impossible

#print axioms OMA.disproof
#print axioms EllipseCounterexample.inEllipse
#print axioms EllipseCounterexample.shiftedArea
#print axioms EllipseCounterexample.centeredArea
