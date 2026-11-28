import FormalConjectures.OEIS.«69923»
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

/-!
Exact compositeness certificates for a closed integer interval.  A complete
certificate with no allowed offsets implies a zero value of the original a n.
The concrete n=49 check allows offsets 69 and 191, and is not a counterexample.
The modular power proof is reused from our TailPowerCertificate.lean, whose
performance design acknowledges Ezekia1 PR 33317, commit
469d12f997743aa401b48cb830d359ff875f27d3.
-/
namespace CompositeCoverCertificates

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

def powerAcc : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | fuel + 1, a, e, m, acc =>
    if e = 0 then acc
    else powerAcc fuel (a * a % m) (e / 2) m
      (if e % 2 = 1 then acc * a % m else acc)

theorem powerAcc_cast (fuel a e m acc : ℕ) (he : e < 2 ^ fuel) :
    (powerAcc fuel a e m acc : ZMod m) =
      (acc : ZMod m) * (a : ZMod m) ^ e := by
  induction fuel generalizing a e acc with
  | zero =>
    have heq : e = 0 := by simpa using he
    subst e
    simp [powerAcc]
  | succ fuel ih =>
    have hsmall : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at he
      omega
    rw [powerAcc]
    split_ifs with hz hp
    · subst e
      simp
    · rw [ih _ _ _ hsmall]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      have heq : e = e / 2 * 2 + 1 := by omega
      conv_rhs => rw [heq, pow_add, pow_mul, pow_two, pow_one]
      rw [mul_pow]
      ring
    · rw [ih _ _ _ hsmall]
      simp only [ZMod.natCast_mod, Nat.cast_mul]
      have heq : e = e / 2 * 2 := by omega
      conv_rhs => rw [heq, pow_mul, pow_two]
      rw [mul_pow]

def modularPower (fuel a e m : ℕ) : ℕ := powerAcc fuel a e m 1 % m

theorem modularPower_cast (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    (modularPower fuel a e m : ZMod m) = (a : ZMod m) ^ e := by
  simp only [modularPower, ZMod.natCast_mod, powerAcc_cast fuel a e m 1 he,
    Nat.cast_one, one_mul]


def compositeValid (fuel value : ℕ) (witness : ℕ × ℕ) : Bool :=
  if witness.1 = 0 then
    decide (1 < witness.2 ∧ witness.2 < value ∧ value % witness.2 = 0)
  else
    decide (1 < value ∧ 0 < witness.2 ∧ witness.2 < value ∧
      value - 1 < 2 ^ fuel ∧ modularPower fuel witness.2 (value - 1) value ≠ 1)

theorem not_prime_of_composite_certificate (fuel value : ℕ) (witness : ℕ × ℕ)
    (h : compositeValid fuel value witness = true) : ¬value.Prime := by
  intro hp
  unfold compositeValid at h
  split_ifs at h with hkind
  · simp only [decide_eq_true_eq] at h
    have hd : witness.2 ∣ value := Nat.dvd_of_mod_eq_zero h.2.2
    rcases hp.eq_one_or_self_of_dvd witness.2 hd with hone | hself <;> omega
  · simp only [decide_eq_true_eq] at h
    obtain ⟨hv, hbpos, hblt, hbound, hfail⟩ := h
    have : Fact value.Prime := ⟨hp⟩
    have hb : (witness.2 : ZMod value) ≠ 0 := by
      intro hz
      have hd : value ∣ witness.2 := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have := Nat.le_of_dvd hbpos hd
      omega
    have hpow := ZMod.pow_card_sub_one_eq_one hb
    have heq := congrArg ZMod.val hpow
    rw [← modularPower_cast fuel witness.2 (value - 1) value hbound,
      ZMod.val_natCast, modularPower, Nat.mod_mod,
      ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hv] at heq
    exact hfail heq

def coverValid (fuel start length : ℕ) (allowed : List ℕ)
    (rows : List (ℕ × (ℕ × ℕ))) : Bool :=
  decide (rows.map Prod.fst = List.range (length + 1)) &&
    rows.all (fun row => decide (row.1 ∈ allowed) ||
      compositeValid fuel (start + row.1) row.2)

theorem prime_offset_allowed (fuel start length : ℕ) (allowed : List ℕ)
    (rows : List (ℕ × (ℕ × ℕ)))
    (h : coverValid fuel start length allowed rows = true)
    (c : ℕ) (hc : c ≤ length) (hp : (start + c).Prime) : c ∈ allowed := by
  simp only [coverValid, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.or_eq_true] at h
  have hmem : c ∈ rows.map Prod.fst := by
    rw [h.1]
    exact List.mem_range.mpr (by omega)
  obtain ⟨row, hrow, heq⟩ := List.mem_map.mp hmem
  rcases h.2 row hrow with ha | hcomp
  · simpa only [heq] using ha
  · exact (not_prime_of_composite_certificate fuel (start + row.1) row.2 hcomp
      (by simpa only [heq] using hp)).elim

theorem original_a_eq_zero_of_cover (n length fuel : ℕ)
    (rows : List (ℕ × (ℕ × ℕ))) (hn : 0 < n)
    (hwidth : Nat.nth Nat.Prime (n - 1) ≤ length)
    (h : coverValid fuel (2 ^ n) length [] rows = true) : OeisA69923.a n = 0 := by
  simp only [OeisA69923.a, if_neg (Nat.ne_of_gt hn)]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro value hmem
  simp only [Finset.mem_filter, Finset.mem_Icc] at hmem
  have hc : value - 2 ^ n ≤ length := by omega
  have heq : 2 ^ n + (value - 2 ^ n) = value := by omega
  have impossible := prime_offset_allowed fuel (2 ^ n) length [] rows h
    (value - 2 ^ n) hc (by rw [heq]; exact hmem.2)
  simpa using impossible

def rows49 : List (ℕ × (ℕ × ℕ)) := [
  (0, (0, 2)),
  (1, (0, 3)),
  (2, (0, 2)),
  (3, (0, 5)),
  (4, (0, 2)),
  (5, (0, 7)),
  (6, (0, 2)),
  (7, (0, 3)),
  (8, (0, 2)),
  (9, (1, 2)),
  (10, (0, 2)),
  (11, (0, 13)),
  (12, (0, 2)),
  (13, (0, 3)),
  (14, (0, 2)),
  (15, (0, 17)),
  (16, (0, 2)),
  (17, (0, 71)),
  (18, (0, 2)),
  (19, (0, 3)),
  (20, (0, 2)),
  (21, (0, 41)),
  (22, (0, 2)),
  (23, (0, 5)),
  (24, (0, 2)),
  (25, (0, 3)),
  (26, (0, 2)),
  (27, (0, 11)),
  (28, (0, 2)),
  (29, (1, 2)),
  (30, (0, 2)),
  (31, (0, 3)),
  (32, (0, 2)),
  (33, (0, 5)),
  (34, (0, 2)),
  (35, (0, 19)),
  (36, (0, 2)),
  (37, (0, 3)),
  (38, (0, 2)),
  (39, (0, 47)),
  (40, (0, 2)),
  (41, (0, 29)),
  (42, (0, 2)),
  (43, (0, 3)),
  (44, (0, 2)),
  (45, (1, 2)),
  (46, (0, 2)),
  (47, (0, 7)),
  (48, (0, 2)),
  (49, (0, 3)),
  (50, (0, 2)),
  (51, (0, 101)),
  (52, (0, 2)),
  (53, (0, 5)),
  (54, (0, 2)),
  (55, (0, 3)),
  (56, (0, 2)),
  (57, (0, 73)),
  (58, (0, 2)),
  (59, (0, 37)),
  (60, (0, 2)),
  (61, (0, 3)),
  (62, (0, 2)),
  (63, (0, 5)),
  (64, (0, 2)),
  (65, (1, 2)),
  (66, (0, 2)),
  (67, (0, 3)),
  (68, (0, 2)),
  (69, (0, 0)),
  (70, (0, 2)),
  (71, (0, 11)),
  (72, (0, 2)),
  (73, (0, 3)),
  (74, (0, 2)),
  (75, (0, 7)),
  (76, (0, 2)),
  (77, (0, 31)),
  (78, (0, 2)),
  (79, (0, 3)),
  (80, (0, 2)),
  (81, (1, 2)),
  (82, (0, 2)),
  (83, (0, 5)),
  (84, (0, 2)),
  (85, (0, 3)),
  (86, (0, 2)),
  (87, (0, 43)),
  (88, (0, 2)),
  (89, (0, 7)),
  (90, (0, 2)),
  (91, (0, 3)),
  (92, (0, 2)),
  (93, (0, 5)),
  (94, (0, 2)),
  (95, (0, 97)),
  (96, (0, 2)),
  (97, (0, 3)),
  (98, (0, 2)),
  (99, (0, 29)),
  (100, (0, 2)),
  (101, (1, 2)),
  (102, (0, 2)),
  (103, (0, 3)),
  (104, (0, 2)),
  (105, (1, 2)),
  (106, (0, 2)),
  (107, (1, 2)),
  (108, (0, 2)),
  (109, (0, 3)),
  (110, (0, 2)),
  (111, (0, 19)),
  (112, (0, 2)),
  (113, (0, 5)),
  (114, (0, 2)),
  (115, (0, 3)),
  (116, (0, 2)),
  (117, (0, 7)),
  (118, (0, 2)),
  (119, (0, 163)),
  (120, (0, 2)),
  (121, (0, 3)),
  (122, (0, 2)),
  (123, (0, 5)),
  (124, (0, 2)),
  (125, (1, 2)),
  (126, (0, 2)),
  (127, (0, 3)),
  (128, (0, 2)),
  (129, (0, 23)),
  (130, (0, 2)),
  (131, (0, 7)),
  (132, (0, 2)),
  (133, (0, 3)),
  (134, (0, 2)),
  (135, (0, 151)),
  (136, (0, 2)),
  (137, (0, 11)),
  (138, (0, 2)),
  (139, (0, 3)),
  (140, (0, 2)),
  (141, (0, 13)),
  (142, (0, 2)),
  (143, (0, 5)),
  (144, (0, 2)),
  (145, (0, 3)),
  (146, (0, 2)),
  (147, (1, 2)),
  (148, (0, 2)),
  (149, (0, 19)),
  (150, (0, 2)),
  (151, (0, 3)),
  (152, (0, 2)),
  (153, (0, 5)),
  (154, (0, 2)),
  (155, (1, 2)),
  (156, (0, 2)),
  (157, (0, 3)),
  (158, (0, 2)),
  (159, (0, 7)),
  (160, (0, 2)),
  (161, (0, 79)),
  (162, (0, 2)),
  (163, (0, 3)),
  (164, (0, 2)),
  (165, (1, 2)),
  (166, (0, 2)),
  (167, (0, 13)),
  (168, (0, 2)),
  (169, (0, 3)),
  (170, (0, 2)),
  (171, (1, 2)),
  (172, (0, 2)),
  (173, (0, 5)),
  (174, (0, 2)),
  (175, (0, 3)),
  (176, (0, 2)),
  (177, (1, 2)),
  (178, (0, 2)),
  (179, (1, 2)),
  (180, (0, 2)),
  (181, (0, 3)),
  (182, (0, 2)),
  (183, (0, 5)),
  (184, (0, 2)),
  (185, (0, 17)),
  (186, (0, 2)),
  (187, (0, 3)),
  (188, (0, 2)),
  (189, (0, 199)),
  (190, (0, 2)),
  (191, (0, 0)),
  (192, (0, 2)),
  (193, (0, 3)),
  (194, (0, 2)),
  (195, (0, 193)),
  (196, (0, 2)),
  (197, (1, 2)),
  (198, (0, 2)),
  (199, (0, 3)),
  (200, (0, 2)),
  (201, (0, 7)),
  (202, (0, 2)),
  (203, (0, 5)),
  (204, (0, 2)),
  (205, (0, 3)),
  (206, (0, 2)),
  (207, (0, 37)),
  (208, (0, 2)),
  (209, (1, 2)),
  (210, (0, 2)),
  (211, (0, 3)),
  (212, (0, 2)),
  (213, (0, 5)),
  (214, (0, 2)),
  (215, (0, 7)),
  (216, (0, 2)),
  (217, (0, 3)),
  (218, (0, 2)),
  (219, (0, 13)),
  (220, (0, 2)),
  (221, (0, 23)),
  (222, (0, 2)),
  (223, (0, 3)),
  (224, (0, 2)),
  (225, (0, 11)),
  (226, (0, 2)),
  (227, (0, 47))
]

theorem checked_cover49 : coverValid 50 (2 ^ 49) 227 [69, 191] rows49 = true := by
  decide

theorem only_two_possible_prime_offsets49 (c : ℕ) (hc : c ≤ 227)
    (hp : (2 ^ 49 + c).Prime) : c = 69 ∨ c = 191 := by
  have h := prime_offset_allowed 50 (2 ^ 49) 227 [69, 191] rows49 checked_cover49 c hc hp
  simpa using h

#print axioms not_prime_of_composite_certificate
#print axioms prime_offset_allowed
#print axioms original_a_eq_zero_of_cover
#print axioms checked_cover49
#print axioms only_two_possible_prime_offsets49

end CompositeCoverCertificates
