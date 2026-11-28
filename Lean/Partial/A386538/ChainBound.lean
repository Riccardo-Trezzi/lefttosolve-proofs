import Lean.Elab.Tactic.Omega

/-!
Exact upper bound for every pair of left-to-right polygonal lattice chains
in a disk of radius seven or twelve, with no bound on the number of vertices. Twice
the area between an upper and a lower chain is the difference of their
trapezoid sums. Vertical edges have zero contribution. Every convex lattice
polygon has this representation after translation of an integer center.
-/
namespace A386538Chains

abbrev Point := Int × Int

inductive Radius where
  | seven | twelve

def sqRadius : Radius → Int
  | .seven => 49
  | .twelve => 144

def twiceMax : Radius → Int
  | .seven => 276
  | .twelve => 848

def disk (r : Radius) (p : Point) : Prop := p.1 ^ 2 + p.2 ^ 2 ≤ sqRadius r

def ord (i : Fin 25) : Int := (i.val : Int) - 12

def heights : Radius → List Int
  | .seven => [0,0,0,0,0,0,3,4,5,6,6,6,7,6,6,6,5,4,3,0,0,0,0,0,0]
  | .twelve => [0,4,6,7,8,9,10,10,11,11,11,11,12,11,11,11,11,10,10,9,8,7,6,4,0]

def potentials : Radius → List Int
  | .seven => [0,0,0,0,0,0,36,120,228,360,508,664,828,992,1148,1296,1428,1536,1620,1656,1656,1656,1656,1656,1656]
  | .twelve => [0,48,168,324,504,708,936,1182,1440,1707,1980,2259,2544,2829,3108,3381,3648,3906,4152,4380,4584,4764,4920,5040,5088]

def height (r : Radius) (i : Fin 25) : Int := (heights r).getD i.val 0

/-- Twelve times the cumulative integral of twice the upper hull height. -/
def potential (r : Radius) (i : Fin 25) : Int := (potentials r).getD i.val 0

def phi (r : Radius) (x : Int) : Int := (potentials r).getD (x+12).toNat 0

private theorem bounds_of_square (x : Int) (h : x^2 ≤ 144) : -12 ≤ x ∧ x ≤ 12 := by
  have hsq : x*x ≤ 144 := by simpa [Int.pow_succ] using h
  constructor
  · by_cases hn : -12 ≤ x
    · exact hn
    have hm := Int.mul_self_le_mul_self (a := 13) (b := -x) (by decide) (by omega)
    rw [Int.neg_mul_neg] at hm
    omega
  · by_cases hn : x ≤ 12
    · exact hn
    have hm := Int.mul_self_le_mul_self (a := 13) (b := x) (by decide) (by omega)
    omega

private theorem index_of_bound (x : Int) (h : -12 ≤ x ∧ x ≤ 12) :
    ∃ i : Fin 25, ord i = x := by
  refine ⟨⟨(x+12).toNat, by omega⟩, ?_⟩
  unfold ord
  simp only
  omega

private theorem disk_indices (r : Radius) (p : Point) (h : disk r p) :
    ∃ i j : Fin 25, ord i = p.1 ∧ ord j = p.2 := by
  have hr : sqRadius r ≤ 144 := by cases r <;> decide
  unfold disk at h
  have hx := Int.sq_nonneg p.1
  have hy := Int.sq_nonneg p.2
  obtain ⟨i,hi⟩ := index_of_bound p.1 (bounds_of_square _ (by omega))
  obtain ⟨j,hj⟩ := index_of_bound p.2 (bounds_of_square _ (by omega))
  exact ⟨i,j,hi,hj⟩

private theorem height_check (r : Radius) :
    ∀ i j : Fin 25, ord i ^ 2 + ord j ^ 2 ≤ sqRadius r →
    -height r i ≤ ord j ∧ ord j ≤ height r i := by cases r <;> decide

private theorem secant_check (r : Radius) :
    ∀ i j : Fin 25, ord i ≤ ord j → ord i ^ 2 ≤ sqRadius r → ord j ^ 2 ≤ sqRadius r →
    12 * ((height r i + height r j) * (ord j - ord i)) ≤ potential r j - potential r i := by cases r <;> decide

private theorem phi_ord (r : Radius) : ∀ i : Fin 25, phi r (ord i) = potential r i := by cases r <;> decide

private theorem phi_range (r : Radius) : ∀ i : Fin 25, 0 ≤ potential r i ∧ potential r i ≤ 6 * twiceMax r := by cases r <;> decide

def trapezoid (a b : Point) : Int := (a.2 + b.2) * (b.1 - a.1)

theorem edge_bound (r : Radius) {a b : Point} (ha : disk r a) (hb : disk r b) (h : a.1 ≤ b.1) :
    12 * trapezoid a b ≤ phi r b.1 - phi r a.1 ∧
    -(phi r b.1 - phi r a.1) ≤ 12 * trapezoid a b := by
  obtain ⟨i,u,hi,hu⟩ := disk_indices r a ha
  obtain ⟨j,v,hj,hv⟩ := disk_indices r b hb
  have hu' := height_check r i u (by simpa [hi,hu,disk] using ha)
  have hv' := height_check r j v (by simpa [hj,hv,disk] using hb)
  have ia : ord i ^ 2 ≤ sqRadius r := by
    rw [hi]; have q := Int.sq_nonneg a.2; unfold disk at ha; omega
  have jb : ord j ^ 2 ≤ sqRadius r := by
    rw [hj]; have q := Int.sq_nonneg b.2; unfold disk at hb; omega
  have hs := secant_check r i j (by simpa [hi,hj] using h) ia jb
  have hp := phi_ord r i
  have hq := phi_ord r j
  rw [hi] at hp
  rw [hj] at hq
  rw [hi,hj] at hs
  rw [hu] at hu'
  rw [hv] at hv'
  have hupp := Int.mul_le_mul_of_nonneg_right (a:=a.2+b.2) (b:=height r i+height r j)
    (c:=b.1-a.1) (by omega) (by omega)
  have hlow := Int.mul_le_mul_of_nonneg_right (a:= -(a.2+b.2)) (b:=height r i+height r j)
    (c:=b.1-a.1) (by omega) (by omega)
  rw [Int.neg_mul] at hlow
  unfold trapezoid
  omega

def integral2 (a : Point) : List Point → Int
  | [] => 0
  | b :: rest => trapezoid a b + integral2 b rest

def endpoint (a : Point) : List Point → Point
  | [] => a
  | b :: rest => endpoint b rest

def chainIn (inside : Point → Prop) (a : Point) : List Point → Prop
  | [] => inside a
  | b :: rest => inside a ∧ a.1 ≤ b.1 ∧ chainIn inside b rest

theorem chain_bound (r : Radius) (a : Point) (bs : List Point) (h : chainIn (disk r) a bs) :
    12 * integral2 a bs ≤ phi r (endpoint a bs).1 - phi r a.1 ∧
    -(phi r (endpoint a bs).1 - phi r a.1) ≤ 12 * integral2 a bs := by
  induction bs generalizing a with
  | nil => simp [integral2,endpoint]
  | cons b bs ih =>
    obtain ⟨ha,hab,ht⟩ := h
    have hb : disk r b := by cases bs <;> simp_all [chainIn]
    have e := edge_bound r ha hb hab
    have t := ih b ht
    simp only [integral2,endpoint]
    omega

theorem origin_area_bound (r : Radius) (a b : Point) (upper lower : List Point)
    (hu : chainIn (disk r) a upper) (hl : chainIn (disk r) b lower) :
    integral2 a upper - integral2 b lower ≤ twiceMax r := by
  have point_range (p : Point) (h : disk r p) : 0 ≤ phi r p.1 ∧ phi r p.1 ≤ 6 * twiceMax r := by
    obtain ⟨i,_,hi,_⟩ := disk_indices r p h
    rw [← hi, phi_ord]; exact phi_range r i
  have ends (p : Point) (ps : List Point) (hh : chainIn (disk r) p ps) :
      disk r p ∧ disk r (endpoint p ps) := by
    induction ps generalizing p with
    | nil => exact ⟨hh,hh⟩
    | cons q qs ih => exact ⟨hh.1,(ih q hh.2.2).2⟩
  have eu := ends a upper hu
  have el := ends b lower hl
  have a₁ := point_range a eu.1
  have a₂ := point_range (endpoint a upper) eu.2
  have b₁ := point_range b el.1
  have b₂ := point_range (endpoint b lower) el.2
  have u := (chain_bound r a upper hu).1
  have l := (chain_bound r b lower hl).2
  omega

/-- Coordinates of the center are expressed in eighths; (2,1) means (1/4,1/8). -/
def shifted (p : Point) : Prop := (8*p.1-2)^2 + (8*p.2-1)^2 ≤ 3136

def baseU : List Point := [(-6,3),(-3,6),(0,7),(3,6),(6,3),(7,0)]
def baseL : List Point := [(-6,-3),(-3,-6),(0,-7),(3,-6),(6,-3),(7,0)]
def up : List Point := [(-3,6),(-1,7),(1,7),(4,6),(6,4),(7,1)]
def low : List Point := [(-3,-6),(3,-6),(5,-5),(7,-1)]

def scaledArea (a b : Point) (u l : List Point) : Int :=
  integral2 a u - integral2 b l

def boundary : List Point := ((-6,-3) :: low) ++ ((-6,3) :: up).reverse

def cross (a b p : Point) : Int :=
  (b.1-a.1)*(p.2-a.2) - (b.2-a.2)*(p.1-a.1)

def supportingEdges (ps : List Point) : Prop :=
  ∀ e ∈ ps.zip (ps.drop 1 ++ ps.take 1), ∀ p ∈ ps, 0 ≤ cross e.1 e.2 p

theorem shifted_convex_boundary : boundary.Nodup ∧ supportingEdges boundary := by
  unfold supportingEdges
  decide

theorem base_attains :
    chainIn (disk .seven) (-7,0) baseU ∧ chainIn (disk .seven) (-7,0) baseL ∧
    scaledArea (-7,0) (-7,0) baseU baseL = 276 := by
  simp only [baseU,baseL,chainIn,disk,sqRadius]
  decide

theorem shifted_attains :
    chainIn shifted (-6,3) up ∧ chainIn shifted (-6,-3) low ∧
    (endpoint (-6,3) up).1 = (endpoint (-6,-3) low).1 ∧
    scaledArea (-6,3) (-6,-3) up low = 278 := by
  simp only [up,low,chainIn,shifted]
  decide

/-- Every admissible upper/lower pair in the origin-centered disk has strictly
less area than the explicit convex lattice polygon in the shifted disk. -/
theorem strict_area_gap (a b : Point) (u l : List Point)
    (hu : chainIn (disk .seven) a u) (hl : chainIn (disk .seven) b l) :
    scaledArea a b u l < scaledArea (-6,3) (-6,-3) up low := by
  have upper := origin_area_bound .seven a b u l hu hl
  rw [shifted_attains.2.2.2]
  unfold scaledArea
  change _ ≤ 276 at upper
  omega

def rebase (c p : Point) : Point := (p.1 - c.1, p.2 - c.2)

private theorem rebase_chain (r : Radius) (c a : Point) (bs : List Point)
    (h : chainIn (fun p => disk r (rebase c p)) a bs) :
    chainIn (disk r) (rebase c a) (bs.map (rebase c)) := by
  induction bs generalizing a with
  | nil => exact h
  | cons b rest ih =>
    obtain ⟨ha,hab,ht⟩ := h
    exact ⟨ha, by change a.1 - c.1 ≤ b.1 - c.1; omega, ih b ht⟩

private theorem integral_rebase (c a : Point) (bs : List Point) :
    integral2 (rebase c a) (bs.map (rebase c)) =
    integral2 a bs - 2 * (c.2 * ((endpoint a bs).1 - a.1)) := by
  induction bs generalizing a with
  | nil => simp [integral2,endpoint]
  | cons b rest ih =>
    simp only [List.map_cons,integral2,endpoint,ih]
    unfold trapezoid rebase
    rw [show b.1 - c.1 - (a.1 - c.1) = b.1 - a.1 by omega]
    simp only [Int.sub_mul,Int.add_mul,Int.mul_sub]
    omega

/-- Integer centers preserve the sharp bound for chains sharing their left
and right abscissas, hence their difference of trapezoid sums. -/
theorem integer_center_area_bound (r : Radius) (c a b : Point) (u l : List Point)
    (hu : chainIn (fun p => disk r (rebase c p)) a u)
    (hl : chainIn (fun p => disk r (rebase c p)) b l)
    (leftMatch : a.1 = b.1) (rightMatch : (endpoint a u).1 = (endpoint b l).1) :
    scaledArea a b u l ≤ twiceMax r := by
  have h := origin_area_bound r _ _ _ _ (rebase_chain r c a u hu) (rebase_chain r c b l hl)
  rw [integral_rebase, integral_rebase, leftMatch, rightMatch] at h
  unfold scaledArea
  omega

def baseBoundary : List Point :=
  [(-7,0),(-6,-3),(-3,-6),(0,-7),(3,-6),(6,-3),(7,0),(6,3),(3,6),(0,7),(-3,6),(-6,3)]

theorem base_convex_boundary : baseBoundary.Nodup ∧ supportingEdges baseBoundary := by
  unfold supportingEdges
  decide

theorem strict_area_gap_all_integer_centers (c a b : Point) (u l : List Point)
    (hu : chainIn (fun p => disk .seven (rebase c p)) a u)
    (hl : chainIn (fun p => disk .seven (rebase c p)) b l)
    (leftMatch : a.1 = b.1) (rightMatch : (endpoint a u).1 = (endpoint b l).1) :
    scaledArea a b u l < scaledArea (-6,3) (-6,-3) up low := by
  have h := integer_center_area_bound .seven c a b u l hu hl leftMatch rightMatch
  rw [shifted_attains.2.2.2]
  change _ ≤ 276 at h
  omega

namespace Radius12

/-- Coordinates are expressed in tenths, so (3,0) means (3/10,0). -/
def shifted (p : Point) : Prop := (10*p.1-3)^2 + (10*p.2)^2 ≤ 14400

def baseU : List Point := [(-11,4),(-10,6),(-6,10),(-4,11),(0,12),(4,11),(6,10),(10,6),(11,4),(12,0)]
def baseL : List Point := [(-11,-4),(-10,-6),(-6,-10),(-4,-11),(0,-12),(4,-11),(6,-10),(10,-6),(11,-4),(12,0)]
def up : List Point := [(-10,6),(-6,10),(-4,11),(5,11),(8,9),(10,7),(11,5),(12,2)]
def low : List Point := [(-10,-6),(-6,-10),(-4,-11),(5,-11),(8,-9),(10,-7),(11,-5),(12,-2)]

def baseBoundary : List Point := ((-12,0) :: baseL) ++ baseU.reverse.tail

def boundary : List Point := ((-11,-4) :: low) ++ ((-11,4) :: up).reverse

theorem base_attains :
    chainIn (disk .twelve) (-12,0) baseU ∧ chainIn (disk .twelve) (-12,0) baseL ∧
    scaledArea (-12,0) (-12,0) baseU baseL = 848 := by
  simp only [baseU,baseL,chainIn,disk,sqRadius]
  decide

theorem shifted_attains :
    chainIn shifted (-11,4) up ∧ chainIn shifted (-11,-4) low ∧
    (endpoint (-11,4) up).1 = (endpoint (-11,-4) low).1 ∧
    scaledArea (-11,4) (-11,-4) up low = 850 := by
  simp only [up,low,chainIn,shifted]
  decide

theorem convex_boundaries : baseBoundary.Nodup ∧ supportingEdges baseBoundary ∧
    boundary.Nodup ∧ supportingEdges boundary := by
  unfold supportingEdges
  decide

theorem strict_area_gap_all_integer_centers (c a b : Point) (u l : List Point)
    (hu : chainIn (fun p => disk .twelve (rebase c p)) a u)
    (hl : chainIn (fun p => disk .twelve (rebase c p)) b l)
    (leftMatch : a.1 = b.1) (rightMatch : (endpoint a u).1 = (endpoint b l).1) :
    scaledArea a b u l < scaledArea (-11,4) (-11,-4) up low := by
  have h := integer_center_area_bound .twelve c a b u l hu hl leftMatch rightMatch
  change _ ≤ 848 at h
  rw [shifted_attains.2.2.2]
  omega

end Radius12

end A386538Chains

#print axioms A386538Chains.origin_area_bound
#print axioms A386538Chains.base_attains
#print axioms A386538Chains.shifted_attains
#print axioms A386538Chains.shifted_convex_boundary
#print axioms A386538Chains.strict_area_gap

#print axioms A386538Chains.base_convex_boundary
#print axioms A386538Chains.strict_area_gap_all_integer_centers

#print axioms A386538Chains.Radius12.base_attains
#print axioms A386538Chains.Radius12.shifted_attains
#print axioms A386538Chains.Radius12.convex_boundaries
#print axioms A386538Chains.Radius12.strict_area_gap_all_integer_centers
