# When shifting the center increases the area of a lattice polygon

Felix Huber asked whether allowing the center of a disk of integer radius to move off the integer lattice can increase the largest possible area of a polygon with lattice vertices. It can. Two explicit counterexamples are given below. The shifted column gives an attained area, which is enough to refute the conjecture.

| Radius | Maximum for any integer center | Shifted center | Area attained |
| --- | --- | --- | --- |
| 7 | 138 | (1/4, 1/8) | 139 |
| 12 | 424 | (3/10, 0) | 425 |

![Comparison of the two polygons in disks of radius seven](A386538.png)

## A short geometric proof at radius seven

Translation by an integer vector preserves the lattice and area, so take the integer center to be the origin. For every lattice point in the closed disk write u = |x| and v = |y|. The disk condition implies u + v ≤ 9 because (u + v)² ≤ 98 and u + v is an integer. It also implies 3u + v ≤ 21. For u ≤ 4 use v ≤ 7, and for u = 5, 6, 7 use v ≤ 4, 3, 0 respectively. By symmetry u + 3v ≤ 21.

In the first quadrant these inequalities cut out the polygon with vertices (0,0), (7,0), (6,3), (3,6), (0,7). Its area is (21 + 27 + 21)/2. Reflecting the outer boundary into the other quadrants gives a convex lattice polygon of area 138. Every admissible vertex lies inside it, and each of its own vertices lies in the disk. Thus 138 is the exact maximum.

Now take the center (1/4, 1/8). The following vertices are in counterclockwise order.

```
(−6,−3)  (−3,−6)  (3,−6)  (5,−5)  (7,−1)  (7,1)
(6,4)    (4,6)    (1,7)   (−1,7)  (−3,6)  (−6,3)
```

The largest squared distance from the center to these vertices is 3125/64, strictly below 49. Convexity of the disk puts the entire polygon inside it. The signed shoelace sum is 278, so the area is 139. The written proof for radius twelve gives the same comparison, with doubled areas 848 and 850. [Radius twelve calculations and vertices](A386538-radius12.md).

## What Lean checks

The Lean formulation represents a convex lattice polygon by its upper and lower boundary chains, each traversed from left to right, allowing vertical edges. For an edge from (x,y) to (X,Y), write T = (y + Y)(X − x). Integration of a linear function on each edge shows that twice the Euclidean area is the sum of T on the upper chain minus the sum on the lower chain. Any simple polygon in a disk is contained in the convex hull of its vertices, again an admissible lattice polygon. These two elementary geometric reductions are the bridge from the chain formulation to ordinary polygonal area.

For each radius the certificate supplies an integer bound H(x) on the absolute height of each lattice column and a potential F(x). Lean checks the disk condition implies the height bound, and checks every possible pair of columns x ≤ X satisfies 12(H(x) + H(X))(X − x) ≤ F(X) − F(x). Thus each admissible edge satisfies |12T| ≤ F(X) − F(x). Summing along a chain cancels the intermediate potential values, for any number of vertices. The ranges of F are [0,1656] and [0,5088], respectively. Applying the inequality to both chains gives the sharp bounds 276 and 848 on twice area. An additional theorem handles every integer translation of the center.

Lean checks both attaining polygons in the centered disks and both strictly better shifted polygons, including the coordinates, vertex containment, supporting edges, doubled areas and the strict comparisons. The final theorems are `A386538Chains.strict_area_gap_all_integer_centers` and `A386538Chains.Radius12.strict_area_gap_all_integer_centers`. The reduction from arbitrary simple polygons to convex chains and the interpretation of the trapezoid formula as Euclidean area are given above in ordinary mathematics. [Lean source](../Lean/Partial/A386538/ChainBound.lean).

The file requires only Lean 4.33.1. Running `lean Lean/Partial/A386538/ChainBound.lean` from the repository root reproduces the axiom reports. The integer witnesses and their doubled areas use no axioms. The general comparison theorems use only Lean's standard propositional extensionality, classical choice and quotient soundness.

Original statement by Felix Huber, 5 August 2025. This repository gives reproducible counterexamples and makes no claim of historical priority. [OEIS A386538](https://oeis.org/A386538) · [Left to Solve problem](https://lefttosolve.com/p/oeis-a386538).
