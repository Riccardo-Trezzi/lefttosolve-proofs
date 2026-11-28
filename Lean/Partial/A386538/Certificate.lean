import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Exact arithmetic certificate for the counterexample to OEIS A386538.

The radius is 7. The two centers are (0,0) and (1/4,1/8).
The certificate proves lattice coordinates, containment of the vertices,
supporting-edge inequalities, and the two signed shoelace sums.

It does not identify the shoelace sum with Lebesgue area, nor prove that
supporting-edge inequalities characterize the geometric convex hull.
Those geometric bridges are required for a complete formal refutation of
the original geometric conjecture.
-/

namespace A386538Certificate

abbrev Point := ℤ × ℤ

def originVertices : List Point :=
  [(-7, 0), (-6, -3), (-3, -6), (0, -7), (3, -6), (6, -3),
   (7, 0), (6, 3), (3, 6), (0, 7), (-3, 6), (-6, 3)]

def shiftedVertices : List Point :=
  [(-6, -3), (-3, -6), (3, -6), (5, -5), (7, -1), (7, 1),
   (6, 4), (4, 6), (1, 7), (-1, 7), (-3, 6), (-6, 3)]

def edges (vs : List Point) : List (Point × Point) :=
  vs.zip (vs.drop 1 ++ vs.take 1)

def cross (a b p : Point) : ℤ :=
  (b.1 - a.1) * (p.2 - a.2) - (b.2 - a.2) * (p.1 - a.1)

def signedTwiceShoelace (vs : List Point) : ℤ :=
  ((edges vs).map fun e => e.1.1 * e.2.2 - e.1.2 * e.2.1).sum

def numeratorDistance (cx8 cy8 : ℤ) (p : Point) : ℤ :=
  (8 * p.1 - cx8) ^ 2 + (8 * p.2 - cy8) ^ 2

theorem origin_vertices_distinct : originVertices.Nodup := by decide

theorem shifted_vertices_distinct : shiftedVertices.Nodup := by decide

theorem origin_vertex_containment :
    ∀ p ∈ originVertices, p.1 ^ 2 + p.2 ^ 2 ≤ 49 := by decide

theorem shifted_vertex_containment_scaled :
    ∀ p ∈ shiftedVertices, numeratorDistance 2 1 p < 3136 := by decide

theorem shifted_vertex_containment :
    ∀ p ∈ shiftedVertices,
      ((p.1 : ℚ) - 1 / 4) ^ 2 + ((p.2 : ℚ) - 1 / 8) ^ 2 < 49 := by
  norm_num [shiftedVertices]

theorem origin_shoelace : signedTwiceShoelace originVertices = 276 := by decide

theorem shifted_shoelace : signedTwiceShoelace shiftedVertices = 278 := by decide

theorem origin_shoelace_area_value :
    (signedTwiceShoelace originVertices : ℚ) / 2 = 138 := by
  rw [origin_shoelace]
  norm_num

theorem shifted_shoelace_area_value :
    (signedTwiceShoelace shiftedVertices : ℚ) / 2 = 139 := by
  rw [shifted_shoelace]
  norm_num

theorem strict_shoelace_gap :
    (signedTwiceShoelace originVertices : ℚ) / 2 <
      (signedTwiceShoelace shiftedVertices : ℚ) / 2 := by
  rw [origin_shoelace_area_value, shifted_shoelace_area_value]
  norm_num

theorem origin_supports_own_vertices :
    ∀ e ∈ edges originVertices, ∀ p ∈ originVertices, 0 ≤ cross e.1 e.2 p := by
  decide

theorem shifted_supports_own_vertices :
    ∀ e ∈ edges shiftedVertices, ∀ p ∈ shiftedVertices, 0 ≤ cross e.1 e.2 p := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem finite_origin_support_certificate :
    ∀ x ∈ Finset.Icc (-7 : ℤ) 7, ∀ y ∈ Finset.Icc (-7 : ℤ) 7,
      x ^ 2 + y ^ 2 ≤ 49 →
      ∀ e ∈ edges originVertices, 0 ≤ cross e.1 e.2 (x, y) := by
  decide

theorem origin_disk_coordinate_bounds (x y : ℤ) (h : x ^ 2 + y ^ 2 ≤ 49) :
    -7 ≤ x ∧ x ≤ 7 ∧ -7 ≤ y ∧ y ≤ 7 := by
  constructor
  · nlinarith [sq_nonneg y, sq_nonneg (x + 7)]
  constructor
  · nlinarith [sq_nonneg y, sq_nonneg (x - 7)]
  constructor
  · nlinarith [sq_nonneg x, sq_nonneg (y + 7)]
  · nlinarith [sq_nonneg x, sq_nonneg (y - 7)]

theorem all_origin_disk_lattice_points_supported (x y : ℤ)
    (h : x ^ 2 + y ^ 2 ≤ 49) :
    ∀ e ∈ edges originVertices, 0 ≤ cross e.1 e.2 (x, y) := by
  obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := origin_disk_coordinate_bounds x y h
  exact finite_origin_support_certificate x (Finset.mem_Icc.mpr ⟨hx₀, hx₁⟩)
    y (Finset.mem_Icc.mpr ⟨hy₀, hy₁⟩) h

theorem integer_center_translation (a b x y : ℤ) :
    (x - a) ^ 2 + (y - b) ^ 2 ≤ 49 ↔
      ((x - a, y - b) : Point).1 ^ 2 + ((x - a, y - b) : Point).2 ^ 2 ≤ 49 := by
  rfl

end A386538Certificate

#print axioms A386538Certificate.strict_shoelace_gap
#print axioms A386538Certificate.all_origin_disk_lattice_points_supported
#print axioms A386538Certificate.shifted_vertex_containment
#print axioms A386538Certificate.shifted_supports_own_vertices
