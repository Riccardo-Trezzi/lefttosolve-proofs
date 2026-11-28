import FormalConjecturesForMathlib.Data.Nat.Full
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace Erdos366PellModular

def step (s : ℕ × ℕ) : ℕ × ℕ :=
  ((3*s.1+8*s.2)%225, (s.1+3*s.2)%225)
def state : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => step (state n)
def good (s : ℕ × ℕ) : Prop :=
  (3 ∣ s.1 → 9 ∣ s.1) ∧ (3 ∣ s.2 → 9 ∣ s.2) ∧
  (5 ∣ s.1 → 25 ∣ s.1) ∧ (5 ∣ s.2 → 25 ∣ s.2)
instance (s : ℕ × ℕ) : Decidable (good s) := by unfold good; infer_instance

set_option maxRecDepth 4096 in
lemma period (n : ℕ) : state (n+60) = state n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+60=(n+60)+1 by omega]
    change step (state (n+60)) = step (state n)
    rw [ih]

lemma repeat_period (q r : ℕ) : state (r+q*60) = state r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, period, ih]

lemma state_mod (n : ℕ) : state n = state (n%60) := by
  calc
    state n = state (n%60+(n/60)*60) := by congr 1; omega
    _ = state (n%60) := repeat_period (n/60) (n%60)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma finite_obstruction : ∀ r : Fin 60, good (state r.val) → 15 ∣ r.val := by
  decide

theorem fifteen_dvd_index (n : ℕ) (h : good (state n)) : 15 ∣ n := by
  rw [state_mod] at h
  have hr : n%60 < 60 := Nat.mod_lt n (by norm_num)
  have hh := finite_obstruction ⟨n%60,hr⟩ h
  change 15 ∣ n%60 at hh
  omega

end Erdos366PellModular
#print axioms Erdos366PellModular.fifteen_dvd_index

namespace Erdos366PellModular

def pell : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => let s := pell n; (3*s.1+8*s.2,s.1+3*s.2)

lemma state_eq_pell_mod (n : ℕ) :
    state n = ((pell n).1%225,(pell n).2%225) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [state, step, pell, ih, Nat.add_mod, Nat.mul_mod]

lemma full_mul_square (a x p : ℕ) (hp : Nat.Prime p) (hpa : ¬ p ∣ a)
    (hf : Nat.Full 3 (a*x^2)) (hd : p ∣ x) : p^2 ∣ x := by
  by_cases hx : x = 0
  · simp [hx]
  have ha : a ≠ 0 := by intro h; subst a; simp at hpa
  have hN : a*x^2 ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hx)
  have hpd : p ∣ a*x^2 := dvd_mul_of_dvd_right (dvd_pow hd (by norm_num)) a
  have hc := hf p (Nat.mem_primeFactors.mpr ⟨hp,hpd,hN⟩)
  have hv := (hp.pow_dvd_iff_le_factorization hN).mp hc
  rw [Nat.factorization_mul ha (pow_ne_zero _ hx), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpa, Nat.factorization_pow,
    Finsupp.smul_apply, smul_eq_mul] at hv
  apply (hp.pow_dvd_iff_le_factorization hx).mpr
  omega

theorem full_pair_fifteen_dvd (n : ℕ)
    (hy : Nat.Full 3 (8*(pell n).2^2))
    (hx : Nat.Full 3 ((pell n).1^2)) : 15 ∣ n := by
  apply fifteen_dvd_index
  rw [state_eq_pell_mod]
  unfold good
  dsimp
  constructor
  · intro h
    have hd : 3 ∣ (pell n).1 := by omega
    have hh := full_mul_square 1 (pell n).1 3 (by norm_num) (by norm_num)
      (by simpa using hx) hd
    norm_num at hh
    omega
  constructor
  · intro h
    have hd : 3 ∣ (pell n).2 := by omega
    have hh := full_mul_square 8 (pell n).2 3 (by norm_num) (by norm_num) hy hd
    norm_num at hh
    omega
  constructor
  · intro h
    have hd : 5 ∣ (pell n).1 := by omega
    have hh := full_mul_square 1 (pell n).1 5 (by norm_num) (by norm_num)
      (by simpa using hx) hd
    norm_num at hh
    omega
  · intro h
    have hd : 5 ∣ (pell n).2 := by omega
    have hh := full_mul_square 8 (pell n).2 5 (by norm_num) (by norm_num) hy hd
    norm_num at hh
    omega

end Erdos366PellModular
#print axioms Erdos366PellModular.full_pair_fifteen_dvd

namespace Erdos366PellModular

lemma pell_identity (n : ℕ) : (pell n).1^2 = 8*(pell n).2^2+1 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
    simp only [pell, Prod.fst, Prod.snd]
    nlinarith [ih]

lemma pell_x_pos (n : ℕ) : 0 < (pell n).1 := by
  induction n with
  | zero => norm_num [pell]
  | succ n ih =>
    simp only [pell, Prod.fst, Prod.snd]
    positivity

lemma pell_y_pos (n : ℕ) : 0 < (pell (n+1)).2 := by
  simp only [pell, Prod.fst, Prod.snd]
  have := pell_x_pos n
  omega

theorem prime_power_index_impossible (q k : ℕ) (hq : Nat.Prime q) :
    ¬ (Nat.Full 3 (8*(pell (q^k)).2^2) ∧ Nat.Full 3 ((pell (q^k)).1^2)) := by
  rintro ⟨hy,hx⟩
  have hd := full_pair_fifteen_dvd (q^k) hy hx
  have h3 : 3 ∣ q^k := dvd_trans (by norm_num : 3 ∣ 15) hd
  have h5 : 5 ∣ q^k := dvd_trans (by norm_num : 5 ∣ 15) hd
  have h3q : 3 ∣ q := (by norm_num : Nat.Prime 3).dvd_of_dvd_pow h3
  have h5q : 5 ∣ q := (by norm_num : Nat.Prime 5).dvd_of_dvd_pow h5
  have he := hq.eq_one_or_self_of_dvd 3 h3q
  have hq3 : q = 3 := by omega
  norm_num [hq3] at h5q

end Erdos366PellModular
#print axioms Erdos366PellModular.prime_power_index_impossible
