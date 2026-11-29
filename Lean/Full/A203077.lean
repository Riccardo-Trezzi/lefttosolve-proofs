import Std

/-!
# OEIS A203077: the proposed uniform displacement bound of six

Source: https://oeis.org/A203077 (comment added by Robert G. Wilson v on January 2, 2012).
Credit: @Riccardo-Trezzi (Riccardo Trezzi), with OpenAI Codex.

Each term is the least unused positive integer whose sum of squares with the
preceding term is odd and composite. The initial term is 1 (one-based indexing).
The target formalizes only the finite numerical bound proposed in the comment.
Its additional asymptotic observation is outside this target.
-/

namespace OMA.S_oeis_a203077

def sumSquares (x y : Nat) : Nat := x*x + y*y

def OddComposite (s : Nat) : Prop :=
  s % 2 = 1 ∧ ∃ u v : Nat, 2 ≤ u ∧ 2 ≤ v ∧ s = u*v

/-- A finite greedy prefix with length `n`, final term `p`, and used set `U`. -/
inductive Prefix : Nat → Nat → (Nat → Prop) → Prop where
  | first : Prefix 1 1 (fun k => k = 1)
  | step {n p x : Nat} {U : Nat → Prop} :
      Prefix n p U → 0 < x → ¬ U x → OddComposite (sumSquares p x) →
      (∀ k, 0 < k → k < x → ¬ U k → ¬ OddComposite (sumSquares p k)) →
      Prefix (n+1) x (fun k => U k ∨ k = x)


def uniformBound : Prop :=
  ∀ (n p : Nat) (U : Nat → Prop), Prefix n p U → p ≤ n+6 ∧ n ≤ p+6

end OMA.S_oeis_a203077

/-!
A203077 finite displacement bound. Credit: @Riccardo-Trezzi, with OpenAI Codex.
The Lean kernel checks each of the 11916 transitions, including the exclusion
of every smaller unused positive candidate and both displacement inequalities
at the index immediately preceding each transition.
-/

namespace A203077Cert

/-- A common multiple of every positive integer up to 17 000. The property
used below is checked exhaustively by the Lean kernel. -/
private def commonMultiple : Nat := 0x1e9e082fd34a2fa8a72d1619dbbb30280f6d0eafdbc1a425e7af66678f505dfb5221197041b0ac990bc663e03d47bb080bf0b862c2c580f25b0282fa11f4d076825287e2a43ccdaf0b07ca14be2e7a63ec0a10dbeacd1e5e617b060421768f2a12e622f2912955274e9a6989d72d4fca102ac7d961d7770f3d5616dce79367d522dc238896b7f3787cab1149bc2f06a861a9d809aa9af8d67f62cc3e7baca14dcbf0076ef5bf9f73a54706d9a26f15f28b06bf5db8e1b6a24196e5a9431128b8fcae32e3adfb5e1f6e20edad0c2443ed105964dd555d5ed5696fa74132fd6e92b04ef316e04a5238dda794e52d78b644c3115f44766b4a37fb7252d7a39771f943c6bb79e9d74c0149f612b8e6b72b06a8d962f5a76a54017535e490d86bf28c7df4a3307319e94c1fe3e6f318026baf8118a5b137c35348d6794e869af17f5c0e2cadcb655bb0737403392dc9ed34d36cc0349180c624598e452de32374063aeaabec9e2c2c9af6750e3a6026b97ab7130bdcab7ba6f943e6837e265cafab1385c492a7009efe97f6fbc842c17cb7dbe9c237552b7ed75a970bc25fffc4a1f8a91cdb81b07742965049699cb3dfa2452ce1eebf89aa561122a7276c96de622e152911b8fe49b78e38dc67dfe492b18ea63b9772e426da03e05a71344f87f71a457ff7b9012100d6159ad6f420ffb44f1f8630d923ba03dd4376a656e390af60890c121993232a48157f070a188d599af7d5efd17efe039e61af5b66974b371ab24f8c850a973aa443524470edf83b3140b5dfed5f0aea1be2f2c7e0d718d60be1ebc54818965a6bab46825638b07b66d7c836b49905e75dc3a30c234d06399d1395770f1ab495d637bbd70512ee07c658701ce3a4501d3f89c15c381e43279cfedfc872e5bd9752f4cc3a7c16e6d2aaa9c3e747fe3d34d6a358804a246a607ea0d87c0b45df968e7469f92d5d62265a9607d0624449017cbab4083eb2ae8ee19877fda4db2bbac9587b4374c9ec0bee4addefff4cfa121f9b7d238e144987685139863d83d4bbb243e44faa4cb56f7fd038638a9002ee5301b0b0f965b31bd55bc17b57c53cc1ebdcc537ff905eda3a6dcde1411900bee5402546eb87efedf2f5a137add7db249670046aabf2b3a2c289b8ae8ef548dea6ab85e072f968afa67f55a63e36656d8e34e470bffbe4d989449382c321302b13245f51c7f935916f147ff44d0e6ca39d01137d343d31dcaab038d42dcaad9efa8355bb94b9306dde2219c157639e3dd1dfa53caddb8fdc355677308eb79ceab2316c9f36ccc4c4125c4b90831a2e3ef893641f16d2e1ff9d91fad6e99bb1e8fb3e23267a5f3b62504d9b2dbcd471c9f64f8b74ded50bb859aa6f276ee221b80e44f94494c8efcaf86f5260b5a6006fb7af95cf2bb5e6cf3c2073321003e5140ff0b39545deb517ecbdaff718d36adf1c6efb9327691e98a8646c939102f833ddd6d6567645c57eabb1b33b048d804ec1e9e35793b0cca5c3f2501485571798ffa55e36508fc0646fb705b738c5921e82e09cc1a7f1249f8b5039af60a0ca88c35c53e68832f95d214c4e2c912c4b1718d6029eabec72aa5cc1381caa00580faf58d86b2634df1471a0b106278ef16cb28cf527a12081a6f6ff4d3a1f996e07271f6e08de45195b5700ca65308beb176499d29eae1a6c0591e56a0289e14b55f38e3e2a4caa09fd7ef493f459c3a1445528b269f3362cf734278fda8ec63494dffd90b3a9d65c57ef9e4d32a71add71d8a5f049859dc300a6fb06de76e2702ae0929875968498390d1a296f7adaf78665e5691304a850da4abd578a77bbcd86614aaa035799699f0ad8c39d8393bab644c0db5b9f9746940628aa6e7cb26ad579df0adb27532706411800d0243f7cf6198381de1f766fa258cc83761ac2d8bda195447dfd479b16254a887856bf6506f4b65fc8ebbd57eb80320d96f0ce35c9cbdbd2a3b6a9cce5aadaf484526b75d6b5ac31af997b4e258381b968b0f1dbd57560edd917b2c177437cb20ab59eaf1b43ca61c3e56771586d29ddc254c5bfb792449d766619df8d447615afa22addd598c322b18e7c530d88c2f9d7bb3c3a862870dfa799c0cc7507d1f9e48cf0d2aeadcf3cee60b83b0a72b3f63cb6c7660d870054cb5b80e9a83befc36eb4e9f74d7bc7bcd21efb825675d6af6a1778e10da57be6299057e2f3351c2abb87b0d6841007455aa9b3c7017ab241249c34ce1fa3eb6a932a050db2054cb1a92afab41f6d7f57aad5b7a67826d6d4f2506c19f45131c9f8e88e7febc61ffdacabf1b1d08a7aa36c24315acdf7b355e7bf8502f7ad0c3dc3ad7637f848d3401ba1a32a1f824528a13b56f0f495b4702302c68bf707c8982606c860c479698fc0d5df35ede62f70aa9486930a0d75fe59e90e4182f1f3c5abddf67aa05a2eeed72dad884f7da93b63cc71571ffbbf21756f9e2aa2cfd1503c172969f5055f30137c6e2f445797c28b10f66c4c0bddccb7195d7803a9885ae39309a9a67f23dfe7787bad95fc8a2c611e18adca078e7b0aaa928aa748c27e79a6ae68ba25a3f94b1a3e748e75ce65810a13be329cc9af6b26f6a6d3b49bec850809272ed96527d62d4bea6578fcae22e81ba1b187fde6d1b7bf719fd854a0c3604f409ef665bd6f1815302dcf83b159b3b508ea284252a1dfb9c7a94ed1f78f78afd3f723793ab78e2971ccc9f91cda2bcdc0e9bc7b9647ad7d9573464072dc722e0eb2c399cb76f852b5df9326086df4cf4b2cd15157691a737ebfd7b521f91ebdcfa812bd4b3117cec000d777d57e197d63c0f5608105432ef9b41bdc2f1d77fd4774ac201880616f79fbff36a1a0d8a5ad9daf1b6cdb87f2475268cf7a4c38074f78f124839a4ef0d7f047192560a135da078bce1dc1a6ac0d17594e5de2b9669873f88066418a41bfb67ac26f1e724b3ba7c6db1ef67cc84adee31b140f5a6e689a927feeb145c6ca474727645699d84ada595d92c463b45d11719140ed6ec13b7c16743365d151df1eac187043a34076a605d4d0b4b29102b7cf6f3c5afd971bf385c30ee7c0483e650294aaa12669cbbc22ce7625d8be4ce973186d4ce80df7b98a1607e3eb5331a4a54ab3dab00c8fc30f983808b1a5c47da80978ccf339970bdadd9a84f086702cd6072e07d7bc6ea7d8ee377383c92b527a0c7fcc195321d9a6e7c4d4e104509c4b4e28f9e62f6d125f0d182b14cd4d63f233a32d5ec01a7ac7017f26fc8e113561ebacae6324cb906d307f1ef296d6750ed2384ee0b213cd3f6e3e180719a8b02ca090a9bd750378bbbce546d3f7981dfda034b032e0a0a81aab31dbc388bf77331c5f4b9499d401b1399dc62c33eca577262ad7032dc31f3b42924ef74cbb282af5b0fcc94ee8ec140a00db01eeb131b29869d07e49bca099ccb070c23184ed4d462d7f6b9ad89daa244cf14d27e04e93bda3da5d40d9639feb232f0cd7b0ccd694c6ed8bf2da8b13b85b0fb9d1075228a9ad858bb988dede839dc8886bfac99aff79e6ebb3e80639447e0f2e641d9ae389240f73014513de4e6b2c68775105ebb0457ae9e28b2cf99e958f665a77e61e01826f41bc699089c25c34c9f1679425dc88cad483ecae73ee5c91252320313a261af0c2345dc073e805df3a890c8798eb8f14227a2068788f977030dee20e85b427e4185412bb06998b659e9e9953487e8ed79df874aec7fd7a8203b7d5205865cf3f63f3ca412e3aece51f0f7309bd08bec67f9326ef7fb5eef356f342689bca4d6c331cbcc0837b8b775cfec6b2e54f140656850e1d5813da34b9e677b75594923dc546cfca668eb989434107d1d8037a3c22b6aa412aa22417a1d8bdd98eeed5b18d9f28b15ed0229eabe20df11ab4cb19b332c5cc079cf008751b1b59a2fad5f48e0fbc28c77504470b3f357a988539bd9b6c43eb4e074b175f614c8dcc051e31914884c0ed56566a01fadab7cab683ba26d4a5b5fea00474ffda3853b63c6850f377218cc01fed06a25effae7159f31f2d16624e8d7e00eb16fab2bbe922c9be454daed550a66d32c2809e6caf57fb63e455a1d04160ce3abd1da9f16113ea2b8bd32401b3b5b71abfbdd9b1b67d16213a97e631aefa9fd8f73f4dcfe15002444e2fd30a490ac5d985907c581fa69005d58c41216448fc478376d1a9745f8dcb8a2653b5b95e45922badbdf281e060921110c75320d41f747a48a3fd03f83fedcb969032d571d35b0479d262748cc8c0333ee13352774cbf75c590490f89e6e5de0a60cc813ed07bcca777a692d63adfd0fcbc361f71b8b68e99feb9c000

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem allDivide :
    (List.range' 1 17000).all (fun d => decide (commonMultiple % d = 0)) = true := by
  decide +kernel

private theorem dividesCommon (d : Nat) (h1 : 1 ≤ d) (h2 : d ≤ 17000) :
    d ∣ commonMultiple := by
  have hm : d ∈ List.range' 1 17000 := List.mem_range'_1.mpr ⟨h1, by omega⟩
  exact Nat.dvd_of_mod_eq_zero (of_decide_eq_true (List.all_eq_true.mp allDivide d hm))

/-- A bounded, one-sided primality test. It is only used to exclude a
nontrivial factorization; a false value makes no assertion. -/
def noSplit (s : Nat) : Bool :=
  if s ≤ 17000 then
    (List.range 131).all fun d => decide (2 ≤ d ∧ d < s → s % d ≠ 0)
  else
    decide (s < 17000 * 17000 ∧ s.gcd commonMultiple = 1)

private theorem orderedFactor {a b B : Nat} (ha : 2 ≤ a) (hab : a ≤ b)
    (hs : a*b < (B+1)*(B+1)) :
    ∃ d, 2 ≤ d ∧ d ≤ B ∧ d < a*b ∧ d ∣ a*b := by
  have hB : a ≤ B := by
    apply Classical.byContradiction
    intro hn
    have h1 : B+1 ≤ a := by omega
    have h2 : B+1 ≤ b := by omega
    exact (Nat.not_le_of_lt hs) (Nat.mul_le_mul h1 h2)
  have hb : 2 ≤ b := by omega
  have hp := Nat.mul_le_mul_left a hb
  exact ⟨a, ha, hB, by omega, Nat.dvd_mul_right a b⟩

private theorem smallFactor {a b B : Nat} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hs : a*b < (B+1)*(B+1)) :
    ∃ d, 2 ≤ d ∧ d ≤ B ∧ d < a*b ∧ d ∣ a*b := by
  by_cases hab : a ≤ b
  · exact orderedFactor ha hab hs
  · rw [Nat.mul_comm] at hs ⊢
    exact orderedFactor hb (by omega) hs

theorem noSplit_sound {s u v : Nat} (h : noSplit s = true) (hu : 2 ≤ u) (hv : 2 ≤ v) :
    s ≠ u*v := by
  intro he
  subst s
  by_cases hsmall : u*v ≤ 17000
  · simp only [noSplit, if_pos hsmall] at h
    have hs : u*v < (130+1)*(130+1) := by omega
    obtain ⟨d, hd, hbound, hlt, hdvd⟩ := smallFactor hu hv hs
    have hm : d ∈ List.range 131 := List.mem_range.mpr (by omega)
    have htest := of_decide_eq_true (List.all_eq_true.mp h d hm)
    exact htest ⟨hd, hlt⟩ (Nat.mod_eq_zero_of_dvd hdvd)
  · simp only [noSplit, if_neg hsmall] at h
    obtain ⟨hS, hg⟩ := of_decide_eq_true h
    have hs : u*v < (17000+1)*(17000+1) := by omega
    obtain ⟨d, hd, hbound, _, hdvd⟩ := smallFactor hu hv hs
    have hgdiv := Nat.dvd_gcd hdvd (dividesCommon d (by omega) hbound)
    rw [hg] at hgdiv
    have := Nat.dvd_one.mp hgdiv
    omega

end A203077Cert

namespace A203077Cert
open OMA.S_oeis_a203077

/-- Values below `lo` have been used; `extra` records the used values above it. -/
structure State where
  prev : Nat
  lo : Nat
  extra : List Nat
  deriving DecidableEq, Repr

def Mark (lo : Nat) (extra : List Nat) (k : Nat) : Prop := k < lo ∨ k ∈ extra

/-- Two greedy prefixes of the same length have the same last value and have used
exactly the same numbers. -/
theorem prefix_unique {n p q : Nat} {U V : Nat → Prop}
    (h : Prefix n p U) (g : Prefix n q V) : p = q ∧ U = V := by
  induction h generalizing q V with
  | first =>
    cases g with
    | first => exact ⟨rfl, rfl⟩
    | step prev _ _ _ _ => cases prev
  | @step n p x U h hx hux hcx hmin ih =>
    cases g with
    | first => cases h
    | @step _ r y V prev hy hvy hcy hymin =>
      obtain ⟨rfl, rfl⟩ := ih prev
      have hxy : x = q := by
        by_cases hl : x < q
        · exact False.elim (hymin x hx hl hux hcx)
        by_cases hr : q < x
        · exact False.elim (hmin q hy hr hvy hcy)
        omega
      cases hxy
      exact ⟨rfl, rfl⟩

/-- All shorter greedy prefixes respect both sides of the proposed bound. -/
def Before (n : Nat) : Prop :=
  ∀ j q V, j < n → Prefix j q V → q ≤ j+6 ∧ j ≤ q+6

def Valid (n : Nat) (s : State) : Prop :=
  ∃ U, Prefix n s.prev U ∧ (∀ k, 0 < k → (U k ↔ Mark s.lo s.extra k)) ∧ Before n

/-- Move the lower boundary over already used values. Any fuel is sound. -/
def compact : Nat → Nat → List Nat → Nat × List Nat
  | 0, lo, xs => (lo, xs)
  | j+1, lo, xs => if lo ∈ xs then compact j (lo+1) (xs.erase lo) else (lo, xs)

theorem compact_spec (fuel lo : Nat) (xs : List Nat) (k : Nat) :
    Mark (compact fuel lo xs).1 (compact fuel lo xs).2 k ↔ Mark lo xs k := by
  induction fuel generalizing lo xs with
  | zero => rfl
  | succ j ih =>
    simp only [compact]
    split
    next h =>
      rw [ih]
      by_cases hk : k = lo
      · subst k
        simp [Mark, h]
      · unfold Mark
        rw [List.mem_erase_of_ne hk]
        have he : k < lo+1 ↔ k < lo := by omega
        rw [he]
    next => rfl

def advance (s : State) (x : Nat) : State :=
  let q := compact 16 s.lo (x :: s.extra)
  ⟨x, q.1, q.2⟩

theorem advance_spec (s : State) (x k : Nat) :
    Mark (advance s x).lo (advance s x).extra k ↔ Mark s.lo s.extra k ∨ k = x := by
  change Mark (compact 16 s.lo (x :: s.extra)).1 (compact 16 s.lo (x :: s.extra)).2 k ↔ _
  rw [compact_spec]
  simp only [Mark, List.mem_cons]
  grind

def reject (v : Nat) : Bool := v % 2 != 1 || noSplit v

theorem reject_sound {v : Nat} (h : reject v = true) : ¬ OddComposite v := by
  rintro ⟨ho, u, w, hu, hw, eq⟩
  have hh : noSplit v = true := by simpa [reject, ho] using h
  exact noSplit_sound hh hu hw eq

/-- A trace entry supplies the offset of the chosen term and one proper factor.
The factor is checked, as are all skipped positive candidates above the lower boundary. -/
def check (s : State) (x d : Nat) : Bool :=
  let v := sumSquares s.prev x
  (0 < x) && (s.lo ≤ x) && !(s.extra.contains x) && (v%2 == 1) &&
    (2 ≤ d) && (2 ≤ v/d) && (v == d*(v/d)) &&
    (List.range' s.lo (x-s.lo)).all (fun k => s.extra.contains k || reject (sumSquares s.prev k))

theorem check_sound {s : State} {x d n : Nat} (h : check s x d = true)
    (hb : s.prev ≤ n+6 ∧ n ≤ s.prev+6) (hs : Valid n s) :
    Valid (n+1) (advance s x) := by
  rcases hs with ⟨U, hp, hU, hbefore⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hx, hlo⟩, hxs⟩, hodd⟩, hd⟩, hq⟩, heq⟩, hsmall⟩
  have hnew : ¬ U x := by
    intro hh
    rcases (hU x hx).mp hh with h | h
    · omega
    · exact hxs h
  refine ⟨fun k => U k ∨ k = x, Prefix.step hp hx hnew ⟨hodd, d, _, hd, hq, heq⟩ ?_, ?_, ?_⟩
  · intro k hk hkx hu
    have hm : ¬ Mark s.lo s.extra k := fun h => hu ((hU k hk).mpr h)
    change k < x at hkx
    have hkl : s.lo ≤ k := Nat.le_of_not_lt (fun h => hm (Or.inl h))
    have hke : k ∉ s.extra := fun h => hm (Or.inr h)
    have hr : k ∈ List.range' s.lo (x-s.lo) := by
      apply List.mem_range'.mpr
      refine ⟨k-s.lo, by omega, ?_⟩
      simp only [Nat.one_mul]
      omega
    have hh := (List.all_eq_true.mp hsmall) k hr
    apply reject_sound
    simpa [List.contains_eq_mem, hke] using hh
  · intro k hk
    change U k ∨ k = x ↔ _
    rw [advance_spec, hU k hk]
  · intro j q V hj hq
    by_cases hlt : j < n
    · exact hbefore j q V hlt hq
    · have he : j = n := by omega
      subst j
      have heq := (prefix_unique hq hp).1
      simpa only [heq] using hb

/-- Four low bits encode the offset from the frontier. Other bits encode the factor minus two. -/
def replay : Nat → State → List Nat → Option State
  | _, s, [] => some s
  | n, s, c :: cs =>
    let x := s.lo + c%16
    if check s x (c/16+2) && decide (s.prev ≤ n+6 ∧ n ≤ s.prev+6) then
      replay (n+1) (advance s x) cs else none

theorem replay_sound (cs : List Nat) {s t : State} {n : Nat} (h : replay n s cs = some t)
    (hs : Valid n s) : Valid (n + cs.length) t := by
  induction cs generalizing n s with
  | nil =>
    have he : s = t := Option.some.inj h
    subst t
    exact hs
  | cons c cs ih =>
    simp only [replay] at h
    split at h
    next hc =>
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hcheck, hb⟩ := hc
      have hh := ih h (check_sound hcheck (of_decide_eq_true hb) hs)
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
    next => contradiction

theorem init_valid : Valid 1 ⟨1, 2, []⟩ := by
  refine ⟨_, Prefix.first, ?_, ?_⟩
  · intro k hk
    simp [Mark]
    omega
  · intro j q V hj hq
    have he : j = 0 := by omega
    subst j
    cases hq
end A203077Cert
namespace A203077Cert
open OMA.S_oeis_a203077
/-- Kernel-checked segments of the greedy prefix, starting at index 1. -/
private theorem point1 : Valid 1 ⟨1, 2, []⟩ := init_valid

private def entries97 : List Nat := [
    54, 55, 48, 56, 183, 50, 185, 16, 48, 49, 48, 48, 48, 50, 49, 176,
    16, 48, 50, 49, 432, 50, 55, 20, 17, 48, 48, 561, 48, 48, 48, 178,
    245, 240, 48, 49, 48, 16, 18, 49, 240, 50, 241, 48, 48, 48, 242, 177,
    48, 16, 48, 560, 48, 176, 944, 48, 240, 48, 1136, 18, 177, 48, 626, 51,
    48, 816, 50, 821, 560, 48, 17, 48, 176, 240, 176, 48, 624, 48, 50, 49,
    176, 1520, 48, 18, 49, 244, 51, 54, 55, 432, 48, 16, 48, 816, 240, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point97 : Valid 97 ⟨97, 98, []⟩ :=
  replay_sound entries97 (s := ⟨1, 2, []⟩) (t := ⟨97, 98, []⟩)
    (n := 1) (by decide +kernel) point1

private def entries193 : List Nat := [
    178, 565, 240, 48, 17, 48, 178, 1777, 20, 435, 48, 242, 51, 48, 182, 51,
    176, 49, 176, 16, 816, 48, 176, 1776, 48, 54, 1585, 48, 17, 240, 51, 56,
    817, 176, 177, 48, 2867, 48, 48, 48, 242, 179, 16, 48, 48, 240, 48, 18,
    49, 176, 50, 1395, 48, 48, 48, 3056, 48, 50, 49, 2160, 50, 241, 48, 48,
    48, 18, 435, 48, 48, 48, 1714, 561, 48, 16, 48, 54, 1585, 48, 49, 3632,
    177, 944, 16, 240, 48, 432, 48, 176, 1138, 51, 16, 48, 434, 49, 2864, 624]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point193 : Valid 193 ⟨193, 194, []⟩ :=
  replay_sound entries193 (s := ⟨97, 98, []⟩) (t := ⟨193, 194, []⟩)
    (n := 97) (by decide +kernel) point97

private def entries289 : List Nat := [
    48, 432, 18, 177, 48, 4274, 561, 244, 53, 3824, 48, 1776, 176, 48, 18, 625,
    48, 48, 48, 178, 241, 48, 16, 48, 242, 2737, 48, 48, 48, 18, 21, 560,
    48, 49, 48, 944, 50, 49, 20, 51, 560, 48, 52, 17, 48, 1585, 48, 48,
    48, 5360, 48, 176, 2352, 48, 1584, 48, 176, 624, 48, 432, 48, 4464, 2160, 48,
    176, 48, 50, 49, 20, 51, 54, 245, 48, 242, 49, 52, 179, 16, 816, 626,
    561, 48, 16, 48, 3696, 48, 18, 49, 560, 50, 21, 176, 48, 49, 48, 4402]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point289 : Valid 289 ⟨291, 289, [291]⟩ :=
  replay_sound entries289 (s := ⟨193, 194, []⟩) (t := ⟨291, 289, [291]⟩)
    (n := 193) (by decide +kernel) point193

private def entries385 : List Nat := [
    51, 48, 822, 51, 176, 49, 1392, 16, 18, 241, 48, 48, 48, 3120, 48, 50,
    49, 1136, 176, 48, 176, 432, 48, 240, 48, 176, 18, 561, 48, 176, 50, 49,
    20, 51, 944, 48, 4976, 48, 176, 48, 240, 18, 625, 48, 176, 50, 49, 176,
    816, 48, 432, 176, 48, 18, 3059, 48, 48, 48, 7154, 243, 16, 48, 48, 2864,
    48, 560, 178, 51, 820, 17, 48, 240, 48, 4272, 48, 624, 6320, 48, 240, 48,
    18, 49, 4656, 176, 48, 176, 18, 4081, 48, 6704, 176, 240, 48, 816, 48, 240]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point385 : Valid 385 ⟨385, 386, []⟩ :=
  replay_sound entries385 (s := ⟨291, 289, [291]⟩) (t := ⟨385, 386, []⟩)
    (n := 289) (by decide +kernel) point289

private def entries481 : List Nat := [
    432, 48, 176, 48, 50, 49, 950, 19, 16, 49, 2352, 48, 240, 48, 18, 49,
    176, 50, 3633, 48, 48, 48, 178, 55, 176, 48, 49, 48, 17, 48, 48, 48,
    1392, 48, 1712, 18, 561, 48, 240, 1136, 1520, 48, 180, 17, 48, 49, 56, 21,
    48, 432, 48, 49, 48, 624, 176, 52, 945, 48, 17, 48, 48, 48, 1520, 48,
    1584, 18, 177, 48, 52, 241, 434, 51, 48, 52, 241, 560, 17, 48, 176, 50,
    49, 176, 16, 48, 240, 176, 48, 432, 48, 18, 49, 9460, 51, 54, 6517, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point481 : Valid 481 ⟨475, 482, []⟩ :=
  replay_sound entries481 (s := ⟨385, 386, []⟩) (t := ⟨475, 482, []⟩)
    (n := 385) (by decide +kernel) point385

private def entries577 : List Nat := [
    560, 240, 48, 432, 3120, 48, 624, 48, 18, 49, 2164, 51, 6320, 48, 18, 1137,
    48, 52, 177, 240, 49, 48, 16, 176, 3826, 5937, 48, 240, 176, 3696, 48, 3122,
    55, 2352, 48, 49, 48, 17, 48, 48, 48, 176, 48, 1136, 18, 51, 176, 48,
    52, 17, 176, 51, 180, 49, 5040, 816, 240, 48, 560, 18, 433, 48, 1776, 1520,
    242, 51, 16, 48, 816, 240, 48, 2864, 48, 240, 18, 1777, 48, 178, 1585, 432,
    48, 242, 2739, 48, 48, 16, 240, 48, 176, 560, 48, 1776, 48, 176, 434, 51]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point577 : Valid 577 ⟨579, 576, [579, 578]⟩ :=
  replay_sound entries577 (s := ⟨475, 482, []⟩) (t := ⟨579, 576, [579, 578]⟩)
    (n := 481) (by decide +kernel) point481

private def entries673 : List Nat := [
    16, 48, 242, 49, 564, 51, 54, 55, 240, 48, 16, 48, 50, 49, 20, 51,
    2480, 48, 176, 48, 1136, 48, 50, 49, 176, 16, 48, 944, 240, 48, 560, 48,
    18, 49, 624, 50, 12337, 48, 48, 48, 432, 48, 624, 5042, 241, 48, 16, 816,
    242, 51, 436, 17, 48, 13232, 48, 5620, 49, 48, 17, 240, 50, 177, 48, 48,
    48, 18, 561, 48, 48, 48, 176, 48, 50, 49, 560, 50, 3697, 48, 48, 48,
    18, 8113, 48, 48, 48, 4400, 48, 50, 49, 176, 4080, 48, 240, 1136, 48, 18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point673 : Valid 673 ⟨675, 673, [675]⟩ :=
  replay_sound entries673 (s := ⟨579, 576, [579, 578]⟩) (t := ⟨675, 673, [675]⟩)
    (n := 577) (by decide +kernel) point577

private def entries769 : List Nat := [
    435, 48, 48, 48, 816, 48, 50, 49, 20, 51, 176, 48, 1776, 48, 432, 48,
    12720, 240, 48, 624, 48, 50, 49, 20, 51, 176, 48, 816, 48, 18, 177, 48,
    48, 48, 240, 48, 50, 49, 20, 51, 240, 48, 7344, 48, 176, 48, 50, 49,
    240, 16, 48, 240, 176, 48, 10416, 48, 18, 49, 176, 50, 5043, 48, 48, 48,
    240, 48, 1392, 3632, 48, 624, 48, 18, 49, 432, 176, 48, 50, 49, 2868, 51,
    16, 48, 560, 48, 948, 17, 48, 49, 244, 51, 176, 48, 18, 51, 240, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point769 : Valid 769 ⟨767, 770, []⟩ :=
  replay_sound entries769 (s := ⟨675, 673, [675]⟩) (t := ⟨767, 770, []⟩)
    (n := 673) (by decide +kernel) point673

private def entries865 : List Nat := [
    1776, 52, 435, 16, 48, 8116, 51, 48, 242, 1713, 48, 48, 48, 176, 48, 50,
    49, 8624, 432, 48, 1136, 176, 48, 240, 48, 50, 49, 176, 16, 48, 50, 49,
    12080, 240, 48, 5552, 240, 48, 18, 241, 48, 48, 48, 3056, 48, 50, 49, 624,
    18032, 48, 18, 49, 432, 2480, 48, 624, 6320, 48, 6704, 48, 176, 2738, 433, 48,
    16, 176, 560, 48, 8624, 48, 240, 2160, 48, 176, 48, 50, 49, 20, 51, 54,
    55, 560, 48, 50, 179, 48, 48, 48, 4084, 49, 48, 17, 176, 50, 7153, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point865 : Valid 865 ⟨863, 866, []⟩ :=
  replay_sound entries865 (s := ⟨767, 770, []⟩) (t := ⟨863, 866, []⟩)
    (n := 769) (by decide +kernel) point769

private def entries961 : List Nat := [
    48, 48, 8112, 48, 4464, 18, 561, 48, 13618, 3825, 180, 243, 48, 4976, 3120, 5936,
    48, 18, 10225, 48, 48, 48, 3696, 48, 816, 240, 48, 15024, 48, 176, 2864, 48,
    624, 48, 176, 4272, 48, 242, 12721, 48, 16, 48, 176, 48, 560, 1520, 48, 176,
    48, 2864, 18, 1393, 48, 176, 432, 176, 48, 4082, 241, 48, 48, 48, 18, 19635,
    48, 48, 48, 1520, 48, 50, 49, 1136, 11696, 48, 4400, 560, 48, 816, 48, 17072,
    240, 48, 624, 48, 50, 49, 20, 51, 54, 6901, 48, 176, 18, 177, 48, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point961 : Valid 961 ⟨961, 962, []⟩ :=
  replay_sound entries961 (s := ⟨863, 866, []⟩) (t := ⟨961, 962, []⟩)
    (n := 865) (by decide +kernel) point865

private def entries1057 : List Nat := [
    48, 240, 48, 176, 432, 48, 54, 819, 48, 48, 3632, 241, 176, 16, 240, 48,
    176, 48, 240, 10736, 48, 4272, 48, 5936, 176, 48, 21744, 48, 15024, 176, 48, 240,
    48, 432, 816, 48, 1712, 48, 4400, 52, 17, 48, 947, 48, 48, 48, 1520, 48,
    240, 434, 6385, 48, 16, 560, 11312, 48, 18, 13617, 48, 48, 48, 9840, 48, 176,
    562, 51, 16, 48, 13234, 49, 240, 3696, 48, 2480, 432, 48, 176, 48, 50, 49,
    1392, 816, 48, 10544, 52, 17, 48, 177, 48, 48, 48, 432, 48, 12912, 176, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point1057 : Valid 1057 ⟨1057, 1058, []⟩ :=
  replay_sound entries1057 (s := ⟨961, 962, []⟩) (t := ⟨1057, 1058, []⟩)
    (n := 961) (by decide +kernel) point961

private def entries1153 : List Nat := [
    560, 48, 18864, 240, 48, 18, 241, 48, 48, 48, 242, 627, 16, 48, 48, 178,
    14065, 48, 48, 48, 240, 48, 50, 49, 564, 51, 16, 48, 178, 51, 16, 48,
    5936, 3120, 48, 944, 48, 176, 1392, 48, 4464, 48, 50, 49, 20, 51, 54, 5365,
    48, 432, 176, 48, 6192, 432, 48, 16944, 48, 2160, 176, 48, 3056, 48, 18, 49,
    176, 50, 817, 48, 48, 48, 628, 49, 48, 17, 20, 51, 816, 48, 178, 1777,
    48, 560, 432, 18, 51, 944, 48, 178, 49, 240, 1584, 48, 240, 4464, 48, 624]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point1153 : Valid 1153 ⟨1153, 1154, []⟩ :=
  replay_sound entries1153 (s := ⟨1057, 1058, []⟩) (t := ⟨1153, 1154, []⟩)
    (n := 1057) (by decide +kernel) point1057

private def entries1249 : List Nat := [
    48, 176, 6512, 48, 242, 177, 48, 16, 48, 240, 48, 944, 52, 17, 48, 13681,
    48, 48, 48, 176, 48, 50, 49, 20, 51, 1584, 48, 176, 48, 1712, 48, 624,
    176, 48, 178, 55, 176, 48, 49, 48, 17, 48, 48, 48, 432, 48, 560, 240,
    48, 178, 23217, 48, 16, 48, 816, 48, 432, 16496, 48, 18, 945, 48, 48, 48,
    240, 48, 176, 20400, 48, 6320, 48, 176, 624, 48, 1136, 48, 50, 49, 240, 16,
    48, 240, 1776, 48, 176, 48, 4976, 52, 17, 48, 177, 48, 48, 48, 240, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point1249 : Valid 1249 ⟨1249, 1250, []⟩ :=
  replay_sound entries1249 (s := ⟨1153, 1154, []⟩) (t := ⟨1249, 1250, []⟩)
    (n := 1153) (by decide +kernel) point1153

private def entries1345 : List Nat := [
    4656, 176, 48, 178, 1137, 48, 48, 48, 1584, 48, 50, 49, 816, 16, 48, 240,
    26480, 48, 432, 48, 18, 49, 244, 51, 12720, 48, 624, 48, 6704, 48, 560, 178,
    51, 16, 48, 6898, 49, 240, 50, 177, 48, 48, 48, 9074, 55, 5936, 48, 49,
    48, 17, 48, 48, 48, 176, 48, 50, 49, 180, 51, 16, 48, 176, 48, 28784,
    48, 18, 49, 176, 50, 241, 48, 48, 48, 242, 1713, 48, 16, 48, 1136, 48,
    18, 49, 2356, 51, 176, 48, 18, 2737, 48, 432, 15600, 562, 433, 48, 16, 16304]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point1345 : Valid 1345 ⟨1345, 1346, []⟩ :=
  replay_sound entries1345 (s := ⟨1249, 1250, []⟩) (t := ⟨1345, 1346, []⟩)
    (n := 1249) (by decide +kernel) point1249

private def entries1441 : List Nat := [
    178, 561, 48, 6322, 51, 48, 176, 16, 48, 176, 4274, 625, 48, 16, 18, 49,
    16752, 50, 21, 176, 48, 49, 48, 1712, 5040, 240, 48, 12912, 48, 17456, 176, 48,
    18, 9073, 48, 48, 48, 178, 561, 48, 16, 48, 240, 48, 624, 560, 48, 18,
    1523, 48, 48, 48, 944, 48, 50, 49, 240, 5360, 48, 240, 4080, 48, 18, 21,
    9840, 48, 49, 48, 816, 176, 52, 179, 16, 48, 240, 48, 48, 18, 7283, 48,
    48, 48, 176, 48, 432, 624, 48, 176, 48, 240, 52, 17, 48, 177, 48, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point1441 : Valid 1441 ⟨1441, 1442, []⟩ :=
  replay_sound entries1441 (s := ⟨1345, 1346, []⟩) (t := ⟨1441, 1442, []⟩)
    (n := 1345) (by decide +kernel) point1345

private def entries1537 : List Nat := [
    48, 816, 48, 50, 49, 176, 432, 48, 21104, 2162, 51, 560, 48, 16, 240, 48,
    2864, 48, 1584, 19376, 48, 178, 561, 48, 48, 48, 18, 945, 48, 48, 48, 240,
    48, 50, 49, 20, 51, 176, 48, 624, 48, 18, 177, 48, 48, 48, 432, 48,
    240, 1778, 177, 48, 16, 13104, 560, 48, 176, 48, 432, 18, 241, 48, 176, 29936,
    176, 48, 946, 1713, 48, 48, 48, 624, 48, 1520, 18, 51, 244, 817, 48, 50,
    51, 16, 48, 2736, 816, 48, 19632, 48, 50, 49, 944, 16, 48, 3824, 1522, 51]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point1537 : Valid 1537 ⟨1539, 1536, [1539, 1538]⟩ :=
  replay_sound entries1537 (s := ⟨1441, 1442, []⟩) (t := ⟨1539, 1536, [1539, 1538]⟩)
    (n := 1441) (by decide +kernel) point1441

private def entries1633 : List Nat := [
    16, 48, 626, 49, 240, 176, 48, 176, 432, 48, 5364, 49, 48, 17, 20, 51,
    9072, 48, 14832, 48, 176, 48, 50, 49, 1584, 16, 48, 6512, 242, 5617, 48, 16,
    560, 176, 48, 18, 241, 48, 48, 48, 4976, 48, 50, 49, 944, 560, 48, 3056,
    52, 17, 48, 27315, 48, 48, 48, 1136, 48, 624, 52, 433, 48, 17, 48, 48,
    48, 18, 241, 48, 48, 48, 818, 177, 48, 16, 48, 560, 48, 176, 432, 48,
    18, 1137, 48, 48, 48, 176, 48, 50, 49, 240, 624, 48, 1392, 5362, 433, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point1633 : Valid 1633 ⟨1631, 1634, []⟩ :=
  replay_sound entries1633 (s := ⟨1539, 1536, [1539, 1538]⟩) (t := ⟨1631, 1634, []⟩)
    (n := 1537) (by decide +kernel) point1537

private def entries1729 : List Nat := [
    176, 2480, 176, 48, 7344, 48, 9840, 176, 48, 240, 48, 432, 242, 51, 2352, 48,
    16, 15216, 48, 944, 48, 816, 240, 48, 178, 241, 48, 48, 48, 2160, 48, 50,
    49, 1136, 16, 48, 6704, 178, 241, 48, 16, 176, 3696, 48, 8112, 48, 176, 560,
    48, 19378, 817, 48, 16, 48, 176, 48, 240, 432, 48, 176, 48, 33392, 18, 51,
    176, 48, 626, 49, 176, 50, 12337, 48, 48, 48, 816, 48, 50, 49, 240, 16,
    48, 50, 49, 20, 51, 54, 55, 80, 48, 176, 48, 11312, 21936, 48, 240, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point1729 : Valid 1729 ⟨1729, 1730, []⟩ :=
  replay_sound entries1729 (s := ⟨1631, 1634, []⟩) (t := ⟨1729, 1730, []⟩)
    (n := 1633) (by decide +kernel) point1633

private def entries1825 : List Nat := [
    50, 49, 5936, 240, 48, 21744, 2352, 48, 816, 48, 176, 240, 48, 434, 177, 48,
    16, 48, 242, 55, 39600, 48, 17, 48, 945, 48, 48, 48, 176, 48, 50, 49,
    432, 1520, 48, 18, 49, 176, 560, 48, 50, 49, 176, 16, 48, 240, 3824, 48,
    432, 48, 5360, 2866, 17841, 48, 240, 50, 49, 244, 51, 16, 48, 816, 48, 1714,
    6385, 48, 48, 48, 560, 48, 624, 1776, 48, 562, 177, 48, 16, 48, 1392, 48,
    176, 10546, 241, 48, 176, 6384, 1776, 48, 176, 48, 2480, 11312, 48, 176, 48, 944]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point1825 : Valid 1825 ⟨1825, 1826, []⟩ :=
  replay_sound entries1825 (s := ⟨1729, 1730, []⟩) (t := ⟨1825, 1826, []⟩)
    (n := 1729) (by decide +kernel) point1729

private def entries1921 : List Nat := [
    240, 48, 18, 241, 48, 48, 48, 242, 561, 48, 16, 48, 178, 3825, 48, 48,
    48, 240, 48, 50, 49, 2484, 51, 16, 48, 178, 51, 16, 48, 176, 52, 17,
    48, 1137, 48, 48, 48, 30898, 433, 48, 16, 48, 8624, 48, 176, 25712, 48, 13616,
    48, 176, 18, 51, 176, 48, 5616, 240, 48, 176, 48, 1136, 944, 48, 176, 48,
    3056, 624, 48, 54, 19, 16, 48, 50, 243, 560, 48, 176, 48, 560, 48, 17456,
    432, 48, 38256, 48, 50, 49, 240, 50, 241, 48, 48, 48, 18, 817, 48, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point1921 : Valid 1921 ⟨1921, 1922, []⟩ :=
  replay_sound entries1921 (s := ⟨1825, 1826, []⟩) (t := ⟨1921, 1922, []⟩)
    (n := 1825) (by decide +kernel) point1825

private def entries2017 : List Nat := [
    48, 432, 48, 50, 49, 20, 51, 816, 48, 1392, 48, 18, 177, 48, 48, 48,
    1138, 177, 48, 16, 48, 1778, 241, 48, 48, 48, 176, 48, 816, 18, 177, 48,
    240, 50, 49, 14064, 50, 179, 48, 48, 16, 5616, 48, 1584, 176, 48, 178, 3059,
    16, 48, 48, 624, 48, 1584, 52, 17, 48, 53, 244, 49, 48, 48, 19762, 1393,
    1136, 48, 5552, 48, 2352, 242, 433, 48, 3632, 50, 49, 240, 16, 48, 176, 2864,
    48, 816, 48, 176, 52, 17, 48, 177, 48, 48, 48, 176, 48, 50, 49, 20]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point2017 : Valid 2017 ⟨2019, 2015, [2019, 2016, 2017]⟩ :=
  replay_sound entries2017 (s := ⟨1921, 1922, []⟩) (t := ⟨2019, 2015, [2019, 2016, 2017]⟩)
    (n := 1921) (by decide +kernel) point1921

private def entries2113 : List Nat := [
    51, 54, 55, 624, 48, 1520, 48, 50, 49, 176, 16, 48, 240, 176, 48, 178,
    9073, 48, 48, 48, 18, 37683, 48, 48, 48, 1716, 49, 48, 17, 624, 176, 48,
    18, 49, 240, 3056, 48, 624, 816, 48, 1136, 48, 50, 49, 20, 51, 176, 48,
    1584, 48, 240, 48, 176, 16944, 48, 436, 49, 48, 17, 1584, 240, 48, 432, 240,
    48, 176, 48, 240, 18, 561, 48, 176, 47216, 176, 48, 242, 179, 48, 48, 16,
    240, 48, 50, 49, 438, 19, 16, 49, 54, 28021, 176, 48, 4400, 48, 48, 18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point2113 : Valid 2113 ⟨2115, 2113, [2115]⟩ :=
  replay_sound entries2113 (s := ⟨2019, 2015, [2019, 2016, 2017]⟩) (t := ⟨2115, 2113, [2115]⟩)
    (n := 2017) (by decide +kernel) point2017

private def entries2209 : List Nat := [
    241, 48, 48, 48, 5040, 48, 6704, 7282, 2737, 48, 16, 560, 432, 48, 624, 48,
    176, 560, 48, 54, 19, 16, 48, 176, 561, 432, 816, 944, 48, 176, 48, 50,
    49, 33776, 16, 48, 50, 49, 20, 51, 944, 48, 176, 48, 18, 19633, 48, 48,
    48, 2864, 48, 28400, 240, 48, 560, 48, 240, 11184, 48, 18, 21, 628, 49, 48,
    48, 52, 243, 48, 16116, 17, 182, 55, 16176, 48, 624, 48, 39536, 944, 48, 4080,
    48, 176, 432, 48, 1392, 48, 176, 5552, 48, 2736, 48, 560, 19952, 48, 176, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point2209 : Valid 2209 ⟨2209, 2210, []⟩ :=
  replay_sound entries2209 (s := ⟨2115, 2113, [2115]⟩) (t := ⟨2209, 2210, []⟩)
    (n := 2113) (by decide +kernel) point2113

private def entries2305 : List Nat := [
    624, 2160, 48, 176, 48, 816, 6384, 48, 18, 179, 48, 48, 48, 1524, 49, 48,
    17, 176, 2352, 48, 18, 49, 7280, 1392, 48, 34544, 560, 48, 240, 48, 50, 49,
    18864, 176, 48, 14960, 4272, 48, 18, 1137, 48, 48, 48, 1392, 48, 240, 178, 3825,
    48, 16, 176, 10544, 48, 944, 48, 176, 18, 241, 48, 176, 43376, 432, 48, 176,
    48, 4464, 3056, 48, 176, 48, 24752, 18, 433, 48, 176, 240, 176, 48, 2352, 48,
    28784, 176, 48, 18, 2739, 48, 48, 48, 26160, 48, 432, 624, 48, 12144, 48, 18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point2305 : Valid 2305 ⟨2307, 2305, [2307]⟩ :=
  replay_sound entries2305 (s := ⟨2209, 2210, []⟩) (t := ⟨2307, 2305, [2307]⟩)
    (n := 2209) (by decide +kernel) point2209

private def entries2401 : List Nat := [
    49, 240, 176, 48, 560, 2160, 48, 944, 48, 12080, 560, 48, 2482, 819, 48, 48,
    16, 240, 48, 176, 18, 4273, 48, 4464, 176, 242, 625, 48, 16, 18, 49, 240,
    48752, 48, 240, 432, 48, 176, 48, 50, 49, 20, 51, 54, 181, 48, 80, 240,
    48, 50, 49, 176, 16, 48, 50, 49, 20, 51, 31536, 48, 1520, 48, 24752, 48,
    240, 40752, 48, 5936, 48, 3696, 1392, 48, 19184, 48, 18, 49, 1776, 432, 48, 944,
    18, 1521, 48, 3056, 176, 240, 48, 13616, 48, 176, 1136, 48, 18, 21, 624, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point2401 : Valid 2401 ⟨2399, 2401, [2403]⟩ :=
  replay_sound entries2401 (s := ⟨2307, 2305, [2307]⟩) (t := ⟨2399, 2401, [2403]⟩)
    (n := 2305) (by decide +kernel) point2305

private def entries2497 : List Nat := [
    49, 48, 11696, 50, 49, 20, 51, 54, 9461, 48, 240, 18, 625, 48, 48, 48,
    37424, 48, 2480, 176, 48, 1136, 48, 240, 52016, 48, 432, 48, 50, 49, 1392, 16,
    48, 944, 178, 241, 48, 16, 18, 49, 14960, 1136, 48, 432, 944, 48, 2160, 48,
    816, 178, 51, 16, 48, 52, 1713, 624, 817, 560, 16, 8624, 48, 1520, 48, 624,
    3632, 48, 176, 48, 1584, 17842, 177, 48, 816, 50, 49, 240, 16, 48, 816, 176,
    48, 3122, 1521, 48, 48, 48, 8304, 48, 50, 49, 1712, 16, 48, 560, 944, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point2497 : Valid 2497 ⟨2497, 2498, []⟩ :=
  replay_sound entries2497 (s := ⟨2399, 2401, [2403]⟩) (t := ⟨2497, 2498, []⟩)
    (n := 2401) (by decide +kernel) point2401

private def entries2593 : List Nat := [
    20400, 48, 18, 49, 560, 176, 48, 50, 49, 240, 16, 48, 240, 17074, 51, 16,
    48, 240, 178, 9073, 48, 944, 176, 18, 241, 48, 1136, 176, 6512, 48, 626, 11313,
    48, 48, 48, 176, 48, 50, 49, 1524, 51, 16, 48, 6704, 48, 562, 179, 48,
    48, 16, 32432, 48, 3056, 176, 48, 178, 819, 16, 48, 48, 54, 177, 48, 49,
    240, 2737, 3824, 16, 8880, 48, 944, 48, 50, 49, 1584, 50, 561, 48, 48, 48,
    240, 48, 50, 49, 1584, 16, 48, 176, 816, 48, 624, 48, 176, 240, 48, 18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point2593 : Valid 2593 ⟨2595, 2593, [2595]⟩ :=
  replay_sound entries2593 (s := ⟨2497, 2498, []⟩) (t := ⟨2595, 2593, [2595]⟩)
    (n := 2497) (by decide +kernel) point2497

private def entries2689 : List Nat := [
    241, 48, 48, 48, 176, 48, 1712, 30896, 48, 176, 48, 2480, 560, 48, 240, 48,
    50, 49, 176, 16, 48, 1136, 176, 48, 944, 48, 624, 1778, 51, 244, 17, 48,
    432, 48, 20784, 48, 2352, 432, 48, 1712, 48, 18, 49, 244, 51, 560, 48, 18,
    561, 48, 432, 50, 49, 240, 176, 48, 176, 626, 3121, 48, 56240, 176, 18, 23217,
    48, 176, 432, 624, 48, 176, 48, 18, 49, 6192, 240, 48, 624, 18, 12913, 48,
    176, 13680, 176, 48, 54576, 48, 240, 176, 48, 18, 563, 48, 48, 48, 1136, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point2689 : Valid 2689 ⟨2689, 2690, []⟩ :=
  replay_sound entries2689 (s := ⟨2595, 2593, [2595]⟩) (t := ⟨2689, 2690, []⟩)
    (n := 2593) (by decide +kernel) point2593

private def entries2785 : List Nat := [
    944, 4080, 48, 240, 48, 3632, 8112, 48, 1392, 48, 50, 49, 25520, 16, 48, 1776,
    432, 48, 1524, 17, 48, 49, 624, 176, 48, 176, 18, 433, 48, 240, 176, 818,
    561, 48, 16, 2864, 13616, 48, 176, 48, 23664, 240, 48, 176, 48, 432, 52, 947,
    16, 48, 436, 51, 48, 15218, 817, 48, 48, 48, 240, 48, 50, 49, 944, 240,
    48, 35376, 11696, 48, 18, 561, 48, 48, 48, 178, 241, 48, 16, 48, 816, 48,
    18, 49, 21104, 46512, 48, 15024, 432, 48, 240, 48, 176, 6192, 48, 1584, 48, 176]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point2785 : Valid 2785 ⟨2785, 2786, []⟩ :=
  replay_sound entries2785 (s := ⟨2689, 2690, []⟩) (t := ⟨2785, 2786, []⟩)
    (n := 2689) (by decide +kernel) point2689

private def entries2881 : List Nat := [
    60146, 1137, 48, 176, 31920, 560, 48, 176, 48, 240, 52, 949, 50, 177, 48, 16,
    16, 18, 433, 48, 48, 48, 10224, 48, 51632, 176, 48, 18416, 48, 2736, 240, 48,
    1712, 48, 19760, 816, 48, 3058, 625, 48, 16, 48, 560, 48, 4976, 26482, 241, 48,
    31152, 50, 49, 16752, 16, 48, 50, 49, 3696, 176, 48, 176, 240, 48, 18, 177,
    48, 48, 48, 4656, 48, 3056, 626, 177, 48, 16, 18, 49, 1136, 50, 561, 48,
    48, 48, 54, 241, 48, 17, 176, 51, 6320, 944, 48, 48, 18, 241, 48, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point2881 : Valid 2881 ⟨2881, 2882, []⟩ :=
  replay_sound entries2881 (s := ⟨2785, 2786, []⟩) (t := ⟨2881, 2882, []⟩)
    (n := 2785) (by decide +kernel) point2785

private def entries2977 : List Nat := [
    48, 626, 8885, 176, 48, 49, 48, 16, 19056, 2480, 48, 49392, 48, 2736, 2160, 48,
    180, 49, 48, 17, 240, 42480, 48, 59312, 2864, 48, 560, 48, 176, 15920, 48, 36272,
    48, 176, 624, 48, 240, 48, 18, 49, 432, 240, 48, 50, 49, 12726, 19, 16,
    49, 4084, 6707, 48, 3824, 240, 176, 48, 432, 48, 50, 49, 176, 16, 48, 560,
    1776, 48, 240, 48, 432, 41840, 48, 18416, 48, 5040, 18, 32817, 48, 8304, 1712, 30384,
    48, 180, 17, 48, 49, 56, 627, 3056, 49, 1520, 49, 48, 240, 176, 560, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point2977 : Valid 2977 ⟨2977, 2978, []⟩ :=
  replay_sound entries2977 (s := ⟨2881, 2882, []⟩) (t := ⟨2977, 2978, []⟩)
    (n := 2881) (by decide +kernel) point2881

private def entries3073 : List Nat := [
    29938, 177, 48, 48, 48, 18, 1585, 48, 48, 48, 176, 48, 50, 49, 12912, 1520,
    48, 944, 432, 48, 624, 48, 10736, 176, 48, 240, 48, 8880, 176, 48, 432, 48,
    816, 242, 561, 48, 432, 50, 49, 240, 16, 48, 240, 7344, 48, 58800, 48, 432,
    52, 17, 48, 21105, 48, 48, 48, 240, 48, 5552, 1712, 48, 3700, 17, 48, 49,
    7156, 51, 432, 48, 28592, 48, 2480, 48, 240, 52, 8625, 48, 17, 48, 48, 48,
    176, 48, 10800, 3120, 48, 816, 48, 4464, 176, 48, 2736, 48, 18, 49, 176, 50]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point3073 : Valid 3073 ⟨3075, 3073, [3075]⟩ :=
  replay_sound entries3073 (s := ⟨2977, 2978, []⟩) (t := ⟨3075, 3073, [3075]⟩)
    (n := 2977) (by decide +kernel) point2977

private def entries3169 : List Nat := [
    1587, 48, 48, 48, 62196, 49, 48, 17, 12720, 6320, 48, 18, 49, 816, 176, 48,
    14832, 23792, 48, 560, 48, 432, 21744, 48, 562, 243, 48, 48, 16, 18, 177, 48,
    48, 48, 242, 177, 48, 16, 48, 242, 15217, 48, 48, 48, 176, 48, 36912, 624,
    48, 176, 48, 50, 49, 1136, 50, 561, 48, 48, 48, 2160, 48, 240, 176, 48,
    178, 36657, 48, 16, 48, 1392, 48, 1712, 4656, 48, 18, 28017, 48, 48, 48, 432,
    48, 23216, 240, 48, 12082, 563, 48, 48, 16, 25776, 48, 50, 49, 4980, 51, 16]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point3169 : Valid 3169 ⟨3165, 3170, []⟩ :=
  replay_sound entries3169 (s := ⟨3075, 3073, [3075]⟩) (t := ⟨3165, 3170, []⟩)
    (n := 3073) (by decide +kernel) point3073

private def entries3265 : List Nat := [
    48, 1138, 241, 48, 16, 176, 242, 945, 48, 176, 50, 49, 5044, 51, 16, 48,
    240, 48, 176, 48, 240, 10416, 48, 18, 23665, 48, 48, 48, 560, 48, 50, 49,
    176, 50, 2481, 48, 48, 48, 6320, 48, 50, 49, 432, 16, 48, 50, 49, 4400,
    176, 48, 240, 4080, 48, 5936, 48, 20720, 1136, 48, 432, 48, 50, 49, 20, 51,
    176, 48, 4082, 51, 180, 17, 48, 43056, 48, 7154, 817, 48, 16, 48, 176, 48,
    18, 49, 12336, 432, 48, 50, 49, 180, 51, 16, 48, 176, 48, 22832, 48, 36336]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point3265 : Valid 3265 ⟨3265, 3266, []⟩ :=
  replay_sound entries3265 (s := ⟨3165, 3170, []⟩) (t := ⟨3265, 3266, []⟩)
    (n := 3169) (by decide +kernel) point3169

private def entries3361 : List Nat := [
    176, 48, 2864, 48, 1776, 240, 48, 434, 241, 48, 16, 48, 560, 48, 18, 49,
    1524, 51, 176, 48, 432, 48, 240, 48, 25776, 61298, 51, 16, 48, 624, 12720, 48,
    432, 48, 176, 4656, 48, 17714, 177, 48, 16, 48, 59696, 48, 18, 49, 244, 51,
    47280, 48, 18, 177, 48, 240, 50, 49, 1392, 50, 13681, 48, 48, 48, 816, 48,
    38640, 176, 48, 5616, 48, 50, 49, 1520, 50, 10417, 48, 48, 48, 240, 48, 1136,
    560, 48, 178, 945, 48, 16, 48, 19634, 1393, 48, 48, 48, 624, 48, 240, 944]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point3361 : Valid 3361 ⟨3361, 3362, []⟩ :=
  replay_sound entries3361 (s := ⟨3265, 3266, []⟩) (t := ⟨3361, 3362, []⟩)
    (n := 3265) (by decide +kernel) point3265

private def entries3457 : List Nat := [
    48, 1712, 48, 176, 19760, 48, 242, 177, 48, 48, 48, 240, 48, 2352, 18, 177,
    48, 52, 179, 48, 34032, 816, 16, 432, 5040, 48, 18, 241, 48, 48, 48, 27826,
    179, 16, 48, 48, 1776, 48, 18, 49, 244, 51, 54, 55, 16112, 48, 16, 48,
    1392, 240, 48, 8112, 48, 18, 49, 2484, 51, 624, 48, 18, 51, 54, 7153, 48,
    19633, 560, 176, 48, 176, 432, 48, 1520, 48, 176, 18, 11185, 48, 176, 624, 240,
    48, 176, 48, 240, 37296, 48, 176, 48, 50, 49, 3696, 16, 48, 1520, 176, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point3457 : Valid 3457 ⟨3457, 3458, []⟩ :=
  replay_sound entries3457 (s := ⟨3361, 3362, []⟩) (t := ⟨3457, 3458, []⟩)
    (n := 3361) (by decide +kernel) point3361

private def entries3553 : List Nat := [
    240, 48, 432, 176, 48, 560, 48, 5360, 18, 51, 2864, 48, 560, 626, 49713, 48,
    16, 240, 178, 4081, 48, 1392, 1584, 624, 48, 944, 48, 50, 49, 20, 51, 6512,
    48, 1136, 48, 4400, 48, 176, 240, 48, 626, 177, 48, 16, 48, 3634, 1713, 48,
    48, 48, 176, 48, 816, 1776, 48, 176, 48, 3056, 242, 433, 48, 16, 9456, 176,
    48, 18, 179, 48, 48, 48, 178, 241, 48, 16, 48, 944, 48, 18, 49, 1716,
    51, 1136, 48, 18, 241, 48, 560, 50, 49, 15600, 50, 55, 20, 17, 48, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point3553 : Valid 3553 ⟨3551, 3553, [3555]⟩ :=
  replay_sound entries3553 (s := ⟨3457, 3458, []⟩) (t := ⟨3551, 3553, [3555]⟩)
    (n := 3457) (by decide +kernel) point3457

private def entries3649 : List Nat := [
    4401, 48, 48, 48, 54, 177, 48, 17, 17456, 561, 624, 432, 1394, 561, 48, 176,
    50, 49, 57776, 16, 48, 50, 49, 432, 4656, 48, 18, 49, 240, 39600, 48, 50,
    49, 176, 16, 48, 50, 49, 176, 2864, 48, 18, 49, 5936, 50, 21, 176, 48,
    49, 48, 51314, 51, 48, 432, 176, 48, 6512, 240, 48, 624, 48, 240, 816, 48,
    242, 181, 54, 19, 16, 48, 48, 240, 7152, 48, 240, 48, 176, 18, 51, 176,
    48, 52, 17, 22064, 51, 816, 176, 48, 48, 176, 48, 240, 432, 48, 560, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point3649 : Valid 3649 ⟨3649, 3650, []⟩ :=
  replay_sound entries3649 (s := ⟨3551, 3553, [3555]⟩) (t := ⟨3649, 3650, []⟩)
    (n := 3553) (by decide +kernel) point3553

private def entries3745 : List Nat := [
    50, 49, 176, 23216, 48, 944, 176, 48, 18, 64305, 48, 48, 48, 432, 48, 18864,
    240, 48, 436, 17, 48, 49, 564, 51, 176, 48, 2480, 48, 47984, 48, 2736, 2160,
    48, 240, 48, 560, 624, 48, 25520, 48, 176, 45744, 48, 52082, 177, 48, 16, 48,
    54, 4083, 48, 48, 240, 1521, 176, 16, 26480, 48, 176, 48, 1136, 1392, 48, 240,
    48, 18, 49, 176, 2352, 48, 50, 49, 176, 16, 48, 50, 49, 20, 51, 13104,
    48, 10736, 48, 432, 48, 4080, 624, 48, 178, 36657, 48, 16, 48, 180, 17, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point3745 : Valid 3745 ⟨3743, 3745, [3747]⟩ :=
  replay_sound entries3745 (s := ⟨3649, 3650, []⟩) (t := ⟨3743, 3745, [3747]⟩)
    (n := 3649) (by decide +kernel) point3649

private def entries3841 : List Nat := [
    49, 1520, 560, 48, 432, 240, 48, 560, 48, 176, 10226, 51, 16, 48, 624, 16304,
    48, 9200, 48, 8304, 1392, 48, 176, 48, 4400, 242, 177, 48, 16, 816, 242, 2353,
    48, 176, 50, 49, 176, 16, 48, 240, 176, 48, 944, 48, 560, 432, 48, 1584,
    48, 50, 49, 560, 16, 48, 1392, 178, 17841, 48, 16, 816, 52, 17, 48, 179,
    48, 48, 48, 15024, 48, 240, 178, 625, 48, 16, 176, 1520, 48, 30000, 48, 176,
    18, 817, 48, 176, 50, 49, 20, 51, 432, 48, 240, 48, 176, 48, 3632, 18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point3841 : Valid 3841 ⟨3843, 3841, [3843]⟩ :=
  replay_sound entries3841 (s := ⟨3743, 3745, [3747]⟩) (t := ⟨3843, 3841, [3843]⟩)
    (n := 3745) (by decide +kernel) point3745

private def entries3937 : List Nat := [
    1521, 48, 176, 50, 49, 176, 7344, 48, 624, 176, 48, 240, 48, 1392, 1136, 48,
    816, 48, 4272, 2480, 48, 28016, 48, 5936, 240, 48, 18032, 48, 240, 18, 75505, 48,
    178, 51, 48, 628, 51, 17520, 48, 816, 48, 240, 48, 176, 18, 20401, 48, 816,
    176, 624, 48, 244, 17, 48, 49, 56, 179, 19056, 49, 240, 49, 48, 17072, 50,
    49, 5040, 50, 945, 48, 48, 48, 18, 179, 48, 48, 48, 1520, 48, 32240, 240,
    48, 52978, 46513, 48, 48, 48, 18, 21, 432, 48, 49, 48, 1776, 26160, 432, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point3937 : Valid 3937 ⟨3937, 3938, []⟩ :=
  replay_sound entries3937 (s := ⟨3843, 3841, [3843]⟩) (t := ⟨3937, 3938, []⟩)
    (n := 3841) (by decide +kernel) point3841

private def entries4033 : List Nat := [
    240, 48, 1520, 624, 48, 7344, 48, 3824, 5552, 48, 1776, 48, 176, 240, 48, 432,
    48, 176, 1136, 48, 13104, 48, 944, 4464, 48, 176, 48, 432, 18416, 48, 176, 48,
    25904, 944, 48, 624, 48, 560, 176, 48, 1392, 48, 62064, 176, 48, 25584, 48, 240,
    19632, 48, 18, 2481, 48, 48, 48, 10416, 48, 1584, 178, 39025, 48, 16, 18, 49,
    25716, 51, 22064, 48, 240, 48, 7152, 48, 50, 49, 432, 176, 48, 176, 52, 17,
    48, 3121, 48, 48, 48, 240, 48, 4656, 2736, 48, 176, 48, 16176, 242, 177, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point4033 : Valid 4033 ⟨4031, 4034, []⟩ :=
  replay_sound entries4033 (s := ⟨3937, 3938, []⟩) (t := ⟨4031, 4034, []⟩)
    (n := 3937) (by decide +kernel) point3937

private def entries4129 : List Nat := [
    52, 17, 242, 51, 48, 560, 240, 176, 48, 242, 179, 48, 48, 16, 45360, 48,
    1712, 8304, 48, 240, 48, 560, 434, 51, 16, 48, 1520, 1776, 48, 26672, 48, 50,
    49, 182, 19, 16, 49, 240, 48, 34224, 48, 1136, 1776, 48, 27312, 48, 176, 432,
    48, 19056, 48, 176, 560, 48, 54, 435, 48, 48, 10224, 51, 16, 176, 48, 48,
    176, 48, 76784, 81776, 48, 78512, 48, 624, 176, 48, 240, 48, 432, 176, 48, 9456,
    48, 29936, 242, 51, 16, 48, 2480, 240, 48, 560, 48, 240, 1712, 48, 27696, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point4129 : Valid 4129 ⟨4129, 4130, []⟩ :=
  replay_sound entries4129 (s := ⟨4031, 4034, []⟩) (t := ⟨4129, 4130, []⟩)
    (n := 4033) (by decide +kernel) point4033

private def entries4225 : List Nat := [
    50, 49, 20, 51, 944, 48, 25904, 48, 240, 48, 50, 49, 84720, 16, 48, 176,
    624, 48, 1136, 48, 176, 58160, 48, 18, 241, 48, 48, 48, 176, 48, 560, 52,
    2353, 48, 17, 48, 48, 48, 432, 48, 57456, 176, 48, 2864, 48, 1136, 176, 48,
    624, 48, 4656, 52, 17, 48, 243, 48, 48, 48, 55344, 48, 9456, 178, 241, 48,
    16, 60656, 6704, 48, 18, 6387, 48, 48, 48, 560, 48, 50, 49, 240, 176, 48,
    176, 1392, 48, 83120, 48, 176, 18, 17521, 48, 176, 50, 49, 1136, 816, 48, 2352]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point4225 : Valid 4225 ⟨4225, 4226, []⟩ :=
  replay_sound entries4225 (s := ⟨4129, 4130, []⟩) (t := ⟨4225, 4226, []⟩)
    (n := 4129) (by decide +kernel) point4129

private def entries4321 : List Nat := [
    432, 48, 176, 48, 63792, 1520, 48, 4080, 48, 1712, 176, 48, 5936, 48, 240, 176,
    48, 432, 48, 1392, 18, 1137, 48, 240, 3824, 26160, 48, 13104, 48, 432, 178, 51,
    78896, 48, 16, 240, 48, 59120, 48, 944, 2160, 48, 1712, 48, 9584, 560, 48, 18,
    177, 48, 48, 48, 240, 48, 176, 242, 26673, 48, 16, 75696, 8304, 48, 176, 48,
    50, 49, 240, 16, 48, 240, 16944, 48, 1584, 48, 1392, 176, 48, 18, 817, 48,
    48, 48, 240, 48, 624, 9072, 48, 432, 48, 14960, 9200, 48, 4656, 48, 50, 49]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point4321 : Valid 4321 ⟨4321, 4320, [4321, 4322]⟩ :=
  replay_sound entries4321 (s := ⟨4225, 4226, []⟩) (t := ⟨4321, 4320, [4321, 4322]⟩)
    (n := 4225) (by decide +kernel) point4225

private def entries4417 : List Nat := [
    1136, 16, 48, 240, 944, 48, 1520, 48, 432, 52, 17, 48, 241, 48, 48, 48,
    562, 177, 48, 16, 48, 14832, 48, 176, 240, 48, 65136, 48, 10544, 560, 48, 176,
    48, 23792, 7344, 48, 176, 48, 18, 49, 180, 51, 10800, 48, 176, 48, 564, 49,
    48, 17, 176, 240, 48, 18, 49, 240, 19440, 48, 240, 18, 625, 48, 432, 50,
    49, 20, 51, 176, 48, 52, 17, 48, 179, 48, 48, 48, 944, 48, 432, 17072,
    48, 1520, 48, 176, 66800, 48, 16304, 48, 176, 816, 48, 78900, 49, 48, 17, 20]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point4417 : Valid 4417 ⟨4419, 4415, [4419, 4416, 4417]⟩ :=
  replay_sound entries4417 (s := ⟨4321, 4320, [4321, 4322]⟩) (t := ⟨4419, 4415, [4419, 4416, 4417]⟩)
    (n := 4321) (by decide +kernel) point4321

private def entries4513 : List Nat := [
    51, 4464, 48, 52, 17, 48, 241, 48, 48, 48, 6512, 48, 93552, 176, 48, 624,
    48, 18, 49, 176, 944, 48, 1136, 816, 48, 96816, 48, 84464, 432, 48, 240, 48,
    27120, 63984, 48, 1712, 48, 50, 49, 560, 16, 48, 50, 49, 240, 2352, 48, 240,
    72176, 48, 27312, 48, 176, 18, 4657, 48, 562, 5361, 176, 48, 240, 48, 3056, 52,
    17, 48, 625, 48, 48, 48, 176, 48, 1584, 3824, 48, 560, 48, 240, 176, 48,
    18, 1521, 48, 48, 48, 2160, 48, 50, 49, 624, 5936, 48, 15216, 3634, 1137, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point4513 : Valid 4513 ⟨4511, 4514, []⟩ :=
  replay_sound entries4513 (s := ⟨4419, 4415, [4419, 4416, 4417]⟩) (t := ⟨4511, 4514, []⟩)
    (n := 4417) (by decide +kernel) point4417

private def entries4609 : List Nat := [
    52, 17, 624, 49, 48, 52, 4081, 944, 49, 48, 16, 18, 49, 436, 51, 3696,
    48, 9840, 48, 240, 48, 176, 560, 48, 27696, 48, 176, 4400, 48, 18, 433, 48,
    48, 48, 176, 48, 240, 52, 241, 48, 17, 48, 48, 48, 20720, 48, 50, 49,
    176, 16, 48, 89136, 176, 48, 178, 817, 48, 48, 48, 560, 48, 11696, 18, 51,
    23856, 48, 432, 944, 48, 178, 1139, 48, 48, 16, 624, 48, 50, 49, 432, 16,
    48, 1712, 178, 51, 16, 48, 6896, 240, 48, 432, 48, 176, 37424, 48, 23216, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point4609 : Valid 4609 ⟨4609, 4610, []⟩ :=
  replay_sound entries4609 (s := ⟨4511, 4514, []⟩) (t := ⟨4609, 4610, []⟩)
    (n := 4513) (by decide +kernel) point4513

private def entries4705 : List Nat := [
    560, 4656, 48, 176, 48, 77744, 3696, 48, 176, 48, 432, 18, 817, 48, 176, 2736,
    176, 48, 9458, 179, 48, 48, 16, 18, 241, 48, 48, 48, 624, 48, 2160, 560,
    48, 242, 43633, 48, 48, 48, 240, 48, 70320, 22064, 48, 816, 48, 50, 49, 1392,
    50, 435, 48, 48, 16, 39536, 48, 176, 18, 3825, 48, 818, 1713, 176, 48, 3056,
    48, 12720, 816, 48, 176, 48, 50, 49, 820, 51, 16, 48, 240, 48, 34548, 17,
    48, 49, 176, 50, 179, 48, 48, 48, 178, 437, 244, 49, 48, 16, 16, 3696]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point4705 : Valid 4705 ⟨4705, 4706, []⟩ :=
  replay_sound entries4705 (s := ⟨4609, 4610, []⟩) (t := ⟨4705, 4706, []⟩)
    (n := 4609) (by decide +kernel) point4609

private def entries4801 : List Nat := [
    816, 48, 4976, 48, 50, 49, 624, 16, 48, 560, 240, 48, 2736, 48, 240, 560,
    48, 18, 9841, 48, 48, 48, 38064, 48, 176, 10224, 48, 240, 48, 176, 432, 48,
    18, 80113, 48, 48, 48, 176, 48, 1392, 9584, 48, 176, 48, 240, 4464, 48, 944,
    48, 50, 49, 176, 16, 48, 50, 49, 176, 50, 433, 48, 48, 48, 18, 243,
    48, 48, 48, 93106, 2481, 48, 16, 48, 79280, 48, 1712, 434, 9457, 48, 560, 3056,
    18, 241, 48, 52, 177, 1522, 51, 48, 944, 176, 6320, 48, 2736, 48, 176, 240]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point4801 : Valid 4801 ⟨4801, 4802, []⟩ :=
  replay_sound entries4801 (s := ⟨4705, 4706, []⟩) (t := ⟨4801, 4802, []⟩)
    (n := 4705) (by decide +kernel) point4705

private def entries4897 : List Nat := [
    48, 1584, 48, 240, 432, 48, 176, 48, 18, 49, 16112, 50, 21, 624, 48, 49,
    48, 176, 3120, 176, 48, 432, 48, 944, 176, 48, 18, 97905, 48, 48, 48, 3060,
    49, 48, 17, 20, 51, 1776, 48, 178, 625, 48, 240, 50, 49, 18864, 16, 48,
    50, 49, 20, 51, 624, 48, 240, 48, 18, 177, 48, 48, 48, 560, 48, 176,
    3056, 48, 1392, 48, 104816, 9584, 48, 176, 48, 624, 18, 177, 48, 2736, 9072, 432,
    48, 1586, 10225, 48, 48, 48, 816, 48, 240, 176, 48, 432, 48, 50, 49, 20]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point4897 : Valid 4897 ⟨4899, 4895, [4899, 4896, 4897]⟩ :=
  replay_sound entries4897 (s := ⟨4801, 4802, []⟩) (t := ⟨4899, 4895, [4899, 4896, 4897]⟩)
    (n := 4801) (by decide +kernel) point4801

private def entries4993 : List Nat := [
    51, 944, 48, 41840, 48, 240, 48, 1136, 560, 48, 178, 433, 48, 16, 48, 50864,
    48, 28784, 624, 48, 816, 48, 240, 38192, 48, 1392, 48, 176, 434, 51, 16, 48,
    13232, 1138, 51, 176, 48, 16, 944, 48, 176, 48, 8112, 240, 48, 176, 48, 18,
    49, 180, 51, 3056, 48, 176, 48, 9842, 11697, 48, 16, 48, 240, 48, 2480, 5360,
    48, 18, 1777, 48, 48, 48, 432, 48, 2352, 240, 48, 3824, 48, 240, 52, 17,
    48, 1393, 48, 48, 48, 43376, 48, 1520, 64880, 48, 240, 48, 176, 434, 5553, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point4993 : Valid 4993 ⟨4991, 4994, []⟩ :=
  replay_sound entries4993 (s := ⟨4899, 4895, [4899, 4896, 4897]⟩) (t := ⟨4991, 4994, []⟩)
    (n := 4897) (by decide +kernel) point4897

private def entries5089 : List Nat := [
    3696, 176, 4976, 48, 624, 48, 6192, 5362, 177, 48, 16, 240, 52, 17, 48, 3059,
    48, 48, 48, 58736, 48, 50, 49, 176, 816, 48, 4080, 176, 48, 6384, 48, 50,
    49, 240, 16, 48, 12272, 1712, 48, 54, 53, 560, 48, 18, 49, 103158, 55, 102320,
    48, 16, 48, 50, 49, 1392, 240, 48, 18, 49, 1136, 176, 48, 176, 240, 48,
    944, 48, 176, 86256, 48, 242, 10801, 48, 48, 48, 176, 48, 50, 49, 21744, 16,
    48, 50, 49, 20, 51, 54, 181, 48, 80, 89072, 48, 560, 176, 48, 2160, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point5089 : Valid 5089 ⟨5089, 5090, []⟩ :=
  replay_sound entries5089 (s := ⟨4991, 4994, []⟩) (t := ⟨5089, 5090, []⟩)
    (n := 4993) (by decide +kernel) point4993

private def entries5185 : List Nat := [
    240, 560, 48, 1776, 48, 4400, 432, 48, 5616, 48, 816, 1392, 48, 178, 1587, 16,
    48, 48, 77744, 48, 18, 49, 240, 624, 48, 6192, 18, 51, 180, 629, 240, 48,
    432, 91186, 177, 48, 48, 48, 240, 48, 624, 18, 177, 48, 16176, 1392, 242, 177,
    48, 16, 1712, 240, 48, 18, 241, 48, 48, 48, 9840, 48, 3824, 176, 48, 816,
    48, 4400, 21104, 48, 240, 48, 50, 49, 81782, 19, 16, 49, 560, 48, 17712, 48,
    1136, 432, 48, 67440, 48, 240, 18, 51, 58160, 48, 2354, 49, 20, 51, 176, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point5185 : Valid 5185 ⟨5185, 5186, []⟩ :=
  replay_sound entries5185 (s := ⟨5089, 5090, []⟩) (t := ⟨5185, 5186, []⟩)
    (n := 5089) (by decide +kernel) point5089

private def entries5281 : List Nat := [
    1586, 2161, 48, 240, 176, 944, 48, 6320, 48, 34160, 240, 48, 176, 48, 432, 1520,
    48, 176, 48, 4272, 816, 48, 76978, 179, 16, 48, 48, 240, 48, 19632, 176, 48,
    105264, 48, 101232, 17072, 48, 434, 2161, 48, 16, 48, 3120, 48, 240, 178, 561, 48,
    66096, 50, 49, 816, 16, 48, 2864, 432, 48, 240, 48, 18, 49, 2480, 176, 48,
    176, 29936, 48, 624, 48, 176, 12080, 48, 432, 48, 240, 4080, 48, 176, 48, 50,
    49, 13232, 16, 48, 432, 52, 6193, 48, 17, 48, 48, 48, 7344, 48, 16112, 176]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point5281 : Valid 5281 ⟨5281, 5282, []⟩ :=
  replay_sound entries5281 (s := ⟨5185, 5186, []⟩) (t := ⟨5281, 5282, []⟩)
    (n := 5185) (by decide +kernel) point5185

private def entries5377 : List Nat := [
    48, 178, 625, 48, 16, 48, 5040, 48, 18, 49, 4084, 51, 1712, 48, 18, 241,
    48, 111984, 50, 49, 20, 51, 240, 48, 242, 1585, 48, 79536, 106992, 240, 48, 560,
    48, 176, 432, 48, 242, 177, 48, 48, 48, 95664, 48, 1712, 624, 48, 176, 48,
    50, 49, 20, 51, 54, 101045, 48, 2866, 49, 14000, 16, 176, 48, 1136, 48, 240,
    176, 48, 36464, 48, 560, 8880, 48, 18, 7153, 48, 48, 48, 1712, 48, 50, 49,
    20, 51, 176, 48, 240, 48, 1392, 48, 50, 49, 2356, 51, 16, 48, 624, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point5377 : Valid 5377 ⟨5377, 5378, []⟩ :=
  replay_sound entries5377 (s := ⟨5281, 5282, []⟩) (t := ⟨5377, 5378, []⟩)
    (n := 5281) (by decide +kernel) point5281

private def entries5473 : List Nat := [
    24752, 48, 176, 560, 48, 240, 48, 176, 432, 48, 1586, 3827, 16, 48, 48, 176,
    48, 816, 240, 48, 176, 48, 240, 115632, 48, 432, 48, 64176, 176, 48, 624, 48,
    2736, 176, 48, 240, 48, 432, 1136, 48, 560, 48, 40880, 2864, 48, 244, 17, 48,
    49, 3636, 51, 176, 48, 2480, 48, 36656, 48, 944, 52, 3121, 48, 17, 48, 48,
    48, 3632, 48, 176, 18, 817, 48, 1520, 176, 240, 48, 26482, 561, 48, 48, 48,
    176, 48, 68720, 432, 48, 176, 48, 50, 49, 24752, 560, 48, 1520, 176, 48, 432]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point5473 : Valid 5473 ⟨5473, 5474, []⟩ :=
  replay_sound entries5473 (s := ⟨5377, 5378, []⟩) (t := ⟨5473, 5474, []⟩)
    (n := 5377) (by decide +kernel) point5377

private def entries5569 : List Nat := [
    48, 50, 49, 176, 16, 48, 14064, 240, 48, 59186, 241, 48, 48, 48, 6704, 48,
    432, 1392, 48, 5616, 48, 44592, 944, 48, 240, 48, 1584, 816, 48, 76784, 48, 50,
    49, 628, 51, 16, 48, 1394, 51, 16, 48, 432, 19440, 48, 4080, 48, 50, 49,
    116720, 16, 48, 50, 49, 10224, 50, 1777, 48, 48, 48, 18, 561, 48, 48, 48,
    36336, 48, 624, 176, 48, 1712, 48, 1776, 944, 48, 432, 48, 3632, 18, 241, 48,
    14832, 50, 49, 4272, 176, 48, 432, 242, 30001, 48, 624, 62000, 240, 48, 41840, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point5569 : Valid 5569 ⟨5569, 5570, []⟩ :=
  replay_sound entries5569 (s := ⟨5473, 5474, []⟩) (t := ⟨5569, 5570, []⟩)
    (n := 5473) (by decide +kernel) point5473

private def entries5665 : List Nat := [
    240, 178, 51, 16, 48, 240, 1712, 48, 18, 177, 48, 48, 48, 240, 48, 50,
    49, 20, 51, 14064, 48, 25904, 48, 176, 48, 50, 49, 180, 51, 16, 48, 176,
    48, 560, 48, 5040, 176, 48, 1136, 48, 2352, 1584, 48, 624, 48, 50, 49, 28016,
    50, 243, 48, 48, 16, 18, 107697, 48, 48, 48, 86576, 48, 816, 52, 561, 48,
    17, 48, 48, 48, 240, 48, 176, 18, 1777, 48, 2482, 561, 176, 48, 2740, 17,
    48, 49, 240, 432, 48, 240, 17520, 48, 176, 48, 816, 99504, 48, 624, 48, 18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point5665 : Valid 5665 ⟨5667, 5665, [5667]⟩ :=
  replay_sound entries5665 (s := ⟨5569, 5570, []⟩) (t := ⟨5667, 5665, [5667]⟩)
    (n := 5569) (by decide +kernel) point5569

private def entries5761 : List Nat := [
    49, 176, 71856, 48, 74736, 176, 48, 178, 84145, 48, 16, 48, 244, 17, 48, 49,
    1136, 65456, 48, 240, 1520, 48, 11696, 48, 50, 49, 5552, 1584, 48, 624, 3824, 48,
    56432, 48, 30000, 98096, 48, 80304, 48, 176, 240, 48, 1136, 48, 176, 52, 17, 48,
    177, 48, 48, 48, 176, 48, 560, 1586, 177, 48, 16, 67184, 86256, 48, 18, 5937,
    48, 48, 48, 27120, 48, 55152, 176, 48, 56624, 48, 240, 52, 17, 48, 817, 48,
    48, 48, 242, 3057, 48, 16, 48, 240, 48, 18, 49, 1776, 50, 1523, 48, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point5761 : Valid 5761 ⟨5759, 5762, []⟩ :=
  replay_sound entries5761 (s := ⟨5667, 5665, [5667]⟩) (t := ⟨5759, 5762, []⟩)
    (n := 5665) (by decide +kernel) point5665

private def entries5857 : List Nat := [
    48, 432, 48, 9840, 816, 48, 10800, 48, 176, 1776, 48, 2160, 48, 176, 18, 6193,
    48, 176, 432, 1136, 48, 176, 48, 18, 49, 624, 34160, 48, 944, 240, 48, 3634,
    179, 16, 48, 48, 6512, 48, 18, 49, 176, 41712, 48, 3120, 18, 241, 48, 1136,
    68336, 242, 1393, 48, 16, 18, 49, 43056, 176, 48, 16112, 240, 48, 180, 49, 48,
    17, 20, 51, 1712, 48, 560, 48, 30192, 48, 176, 2736, 48, 240, 48, 176, 107184,
    48, 436, 17, 48, 49, 5616, 50, 433, 48, 48, 48, 176, 48, 240, 52, 10225]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point5857 : Valid 5857 ⟨5857, 5856, [5857, 5860]⟩ :=
  replay_sound entries5857 (s := ⟨5759, 5762, []⟩) (t := ⟨5857, 5856, [5857, 5860]⟩)
    (n := 5761) (by decide +kernel) point5761

private def entries5953 : List Nat := [
    48, 17, 48, 48, 48, 18, 179, 48, 48, 48, 560, 48, 1712, 7152, 48, 2160,
    48, 4464, 240, 48, 18, 1521, 48, 48, 48, 178, 12341, 624, 48, 49, 48, 16,
    18, 49, 564, 51, 54, 437, 48, 176, 1778, 177, 48, 16, 48, 1712, 48, 176,
    240, 48, 432, 48, 240, 18, 177, 48, 432, 50, 49, 20, 51, 54, 55, 80,
    48, 50, 433, 48, 48, 48, 4464, 48, 50, 49, 176, 624, 48, 4976, 560, 48,
    4656, 48, 240, 624, 48, 3056, 48, 50, 49, 111600, 176, 48, 624, 116912, 48, 19952]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point5953 : Valid 5953 ⟨5953, 5954, []⟩ :=
  replay_sound entries5953 (s := ⟨5857, 5856, [5857, 5860]⟩) (t := ⟨5953, 5954, []⟩)
    (n := 5857) (by decide +kernel) point5857

private def entries6049 : List Nat := [
    48, 1520, 18, 8113, 48, 18032, 4976, 240, 48, 120562, 177, 48, 48, 48, 18, 177,
    48, 48, 48, 560, 48, 50, 49, 20, 51, 47472, 48, 19184, 48, 176, 48, 50,
    49, 4400, 16, 48, 122864, 176, 48, 14960, 48, 240, 176, 48, 18, 1137, 48, 48,
    48, 242, 1585, 48, 16, 48, 240, 48, 560, 129264, 48, 2352, 48, 1584, 560, 48,
    9072, 48, 50, 49, 16496, 560, 48, 240, 12336, 48, 18, 177, 48, 48, 48, 36656,
    48, 176, 52, 5555, 16, 48, 54, 53, 19376, 48, 48, 16, 240, 48, 176, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point6049 : Valid 6049 ⟨6049, 6050, []⟩ :=
  replay_sound entries6049 (s := ⟨5953, 5954, []⟩) (t := ⟨6049, 6050, []⟩)
    (n := 5953) (by decide +kernel) point5953

private def entries6145 : List Nat := [
    50, 49, 74352, 6192, 48, 18, 49, 176, 86576, 48, 50, 49, 176, 16, 48, 50,
    49, 20, 51, 240, 48, 9200, 48, 624, 48, 11312, 240, 48, 178, 241, 48, 16,
    48, 242, 437, 1584, 48, 17, 48, 25906, 54577, 560, 48, 240, 48, 176, 52, 121201,
    48, 17, 48, 48, 48, 3696, 48, 624, 944, 48, 176, 48, 240, 432, 48, 176,
    48, 22512, 1584, 48, 84464, 48, 50, 49, 176, 16, 48, 5040, 176, 48, 432, 48,
    3632, 240, 48, 18, 8305, 48, 48, 48, 13616, 48, 432, 178, 51, 16, 48, 176]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point6145 : Valid 6145 ⟨6145, 6146, []⟩ :=
  replay_sound entries6145 (s := ⟨6049, 6050, []⟩) (t := ⟨6145, 6146, []⟩)
    (n := 6049) (by decide +kernel) point6049

private def entries6241 : List Nat := [
    624, 48, 240, 48, 50, 49, 9844, 51, 16, 48, 944, 48, 560, 48, 176, 240,
    48, 18, 177, 48, 48, 48, 242, 68593, 48, 16, 48, 176, 48, 25712, 5552, 48,
    176, 48, 109296, 18, 51, 176, 48, 41458, 49, 176, 12080, 48, 816, 176, 48, 18,
    241, 48, 48, 48, 432, 48, 7344, 560, 48, 1392, 48, 18, 49, 2352, 176, 48,
    50, 49, 182, 19, 16, 49, 432, 48, 626, 69553, 48, 48, 48, 1776, 48, 176,
    6384, 48, 624, 48, 176, 4656, 48, 240, 48, 18, 49, 1140, 51, 240, 48, 123440]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point6241 : Valid 6241 ⟨6241, 6242, []⟩ :=
  replay_sound entries6241 (s := ⟨6145, 6146, []⟩) (t := ⟨6241, 6242, []⟩)
    (n := 6145) (by decide +kernel) point6145

private def entries6337 : List Nat := [
    48, 176, 48, 50, 49, 240, 2160, 48, 240, 176, 48, 7152, 48, 50, 49, 176,
    16, 48, 50, 49, 135984, 2736, 48, 1136, 816, 48, 1520, 48, 50, 49, 27696, 16,
    48, 560, 52, 91185, 48, 17, 48, 48, 48, 18, 433, 48, 48, 48, 818, 177,
    48, 16, 48, 23794, 177, 48, 48, 48, 18, 89265, 48, 48, 48, 176, 48, 4080,
    560, 48, 176, 48, 624, 2352, 48, 19376, 48, 16944, 176, 48, 240, 48, 7152, 176,
    48, 178, 2867, 48, 48, 16, 18, 6705, 48, 48, 48, 10544, 48, 240, 1776, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point6337 : Valid 6337 ⟨6337, 6338, []⟩ :=
  replay_sound entries6337 (s := ⟨6241, 6242, []⟩) (t := ⟨6337, 6338, []⟩)
    (n := 6241) (by decide +kernel) point6241

private def entries6433 : List Nat := [
    1136, 48, 30576, 13232, 48, 432, 48, 2480, 18, 241, 48, 432, 944, 624, 48, 54,
    177, 48, 49, 90224, 74737, 52, 14067, 16, 240, 4272, 48, 240, 52, 625, 48, 17,
    48, 48, 48, 176, 48, 49392, 16496, 48, 818, 561, 48, 16, 48, 434, 179, 48,
    48, 16, 18, 21, 240, 48, 49, 48, 10800, 50, 49, 3120, 6192, 48, 944, 432,
    48, 240, 48, 50, 49, 6896, 16, 48, 3056, 944, 48, 628, 17, 48, 49, 240,
    176, 48, 176, 2160, 48, 560, 48, 176, 100786, 51, 16, 48, 240, 818, 177, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point6433 : Valid 6433 ⟨6431, 6434, []⟩ :=
  replay_sound entries6433 (s := ⟨6337, 6338, []⟩) (t := ⟨6431, 6434, []⟩)
    (n := 6337) (by decide +kernel) point6337

private def entries6529 : List Nat := [
    66098, 1393, 20, 179, 48, 242, 51, 48, 1520, 432, 48, 10800, 176, 48, 1712, 48,
    240, 176, 48, 7280, 48, 816, 10416, 48, 2160, 48, 560, 944, 48, 18, 8881, 48,
    48, 48, 122352, 48, 1392, 240, 48, 6512, 48, 18, 49, 432, 50, 3697, 48, 48,
    48, 624, 48, 176, 44016, 48, 240, 48, 176, 560, 48, 18, 21, 240, 48, 49,
    48, 146160, 50, 49, 240, 84144, 48, 240, 12272, 48, 816, 48, 1584, 176, 48, 21936,
    48, 624, 176, 48, 240, 48, 1584, 434, 51, 110640, 48, 16, 2864, 48, 560, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point6529 : Valid 6529 ⟨6529, 6530, []⟩ :=
  replay_sound entries6529 (s := ⟨6431, 6434, []⟩) (t := ⟨6529, 6530, []⟩)
    (n := 6433) (by decide +kernel) point6433

private def entries6625 : List Nat := [
    2480, 816, 48, 944, 48, 240, 52, 17, 48, 817, 48, 48, 48, 946, 30385, 48,
    16, 48, 54, 177, 48, 49, 50, 43955, 18416, 48, 240, 48, 2160, 48, 50, 49,
    816, 7280, 48, 560, 98096, 48, 176, 48, 50, 49, 560, 16, 48, 432, 176, 48,
    3122, 5937, 48, 48, 48, 944, 48, 6896, 240, 48, 3632, 48, 240, 11314, 3121, 48,
    16, 2160, 3824, 48, 18, 21, 244, 49, 48, 48, 1136, 10416, 624, 48, 560, 48,
    57456, 1584, 48, 18, 177, 48, 48, 48, 38002, 177, 48, 16, 48, 3698, 55, 944]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point6625 : Valid 6625 ⟨6623, 6624, [6630, 6625]⟩ :=
  replay_sound entries6625 (s := ⟨6529, 6530, []⟩) (t := ⟨6623, 6624, [6630, 6625]⟩)
    (n := 6529) (by decide +kernel) point6529

private def entries6721 : List Nat := [
    48, 17, 48, 241, 48, 48, 48, 176, 48, 64176, 15024, 48, 624, 48, 95664, 176,
    48, 56880, 48, 560, 176, 48, 1392, 48, 432, 52, 63985, 48, 17, 48, 48, 48,
    240, 48, 1776, 7344, 48, 178, 134193, 48, 16, 48, 1394, 243, 48, 48, 16, 18,
    241, 48, 48, 48, 242, 177, 48, 16, 48, 46320, 48, 176, 5362, 241, 48, 176,
    816, 432, 48, 176, 48, 2160, 138800, 48, 176, 48, 58800, 2736, 48, 1136, 48, 240,
    176, 48, 432, 48, 115056, 176, 48, 560, 48, 3056, 944, 48, 4464, 48, 432, 28400]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point6721 : Valid 6721 ⟨6721, 6722, []⟩ :=
  replay_sound entries6721 (s := ⟨6623, 6624, [6630, 6625]⟩) (t := ⟨6721, 6722, []⟩)
    (n := 6625) (by decide +kernel) point6625

private def entries6817 : List Nat := [
    48, 3826, 243, 16, 48, 48, 178, 1137, 48, 48, 48, 19440, 48, 50, 49, 628,
    51, 16, 48, 22832, 48, 240, 48, 176, 242, 51, 14064, 48, 16, 6704, 48, 1520,
    48, 37680, 240, 48, 176, 48, 240, 624, 48, 176, 48, 83312, 432, 48, 8112, 48,
    624, 176, 48, 240, 48, 1712, 176, 48, 432, 48, 70512, 6320, 48, 244, 49, 48,
    17, 110640, 4080, 48, 240, 178, 561, 48, 624, 432, 816, 48, 562, 7283, 16, 48,
    48, 1136, 48, 18, 49, 14832, 176, 48, 176, 240, 48, 1584, 48, 176, 2480, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point6817 : Valid 6817 ⟨6817, 6818, []⟩ :=
  replay_sound entries6817 (s := ⟨6721, 6722, []⟩) (t := ⟨6817, 6818, []⟩)
    (n := 6721) (by decide +kernel) point6721

private def entries6913 : List Nat := [
    434, 119281, 48, 48, 48, 176, 48, 50, 49, 816, 16, 48, 560, 242, 51, 16,
    48, 624, 176, 48, 944, 48, 17456, 176, 48, 624, 48, 240, 103664, 48, 44400, 48,
    1520, 1712, 48, 432, 48, 14064, 73904, 48, 240, 48, 71664, 560, 48, 5616, 48, 432,
    52, 17, 48, 121905, 48, 48, 48, 5040, 48, 176, 1136, 48, 51632, 48, 176, 1392,
    48, 18, 45361, 48, 48, 48, 176, 48, 50, 49, 8304, 560, 48, 18, 49, 240,
    75504, 48, 50, 49, 176, 16, 48, 5616, 176, 48, 3056, 48, 7280, 432, 48, 240]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point6913 : Valid 6913 ⟨6913, 6914, []⟩ :=
  replay_sound entries6913 (s := ⟨6817, 6818, []⟩) (t := ⟨6913, 6914, []⟩)
    (n := 6817) (by decide +kernel) point6817

private def entries7009 : List Nat := [
    48, 1392, 79472, 48, 36466, 181, 240, 48, 49, 48, 16, 624, 240, 48, 18, 241,
    48, 48, 48, 242, 561, 48, 16, 48, 242, 177, 48, 48, 48, 240, 48, 176,
    3696, 48, 1394, 2355, 16, 48, 48, 176, 48, 816, 434, 177, 48, 64304, 240, 18,
    51, 176, 48, 432, 176, 48, 42800, 48, 1392, 176, 48, 2480, 48, 624, 8112, 48,
    560, 48, 50, 49, 240, 50, 817, 48, 48, 48, 18, 13619, 48, 48, 48, 1712,
    48, 1136, 114032, 48, 240, 48, 18, 49, 2480, 176, 48, 176, 2160, 48, 816, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point7009 : Valid 7009 ⟨7009, 7010, []⟩ :=
  replay_sound entries7009 (s := ⟨6913, 6914, []⟩) (t := ⟨7009, 7010, []⟩)
    (n := 6913) (by decide +kernel) point6913

private def entries7105 : List Nat := [
    176, 240, 48, 120560, 48, 240, 624, 48, 176, 48, 26480, 944, 48, 176, 48, 1584,
    52, 1777, 48, 17, 48, 48, 48, 18, 3697, 48, 48, 48, 816, 48, 50, 49,
    59696, 50, 241, 48, 48, 48, 624, 48, 2864, 18, 51, 240, 48, 176, 432, 48,
    180, 17, 48, 49, 816, 50, 30897, 48, 48, 48, 432, 48, 176, 944, 48, 7346,
    177, 48, 48, 48, 3824, 48, 50, 49, 19190, 19, 16, 49, 432, 48, 176, 48,
    18, 49, 816, 240, 48, 1136, 176, 48, 624, 48, 240, 176, 48, 178, 2163, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point7105 : Valid 7105 ⟨7103, 7104, [7106, 7105]⟩ :=
  replay_sound entries7105 (s := ⟨7009, 7010, []⟩) (t := ⟨7103, 7104, [7106, 7105]⟩)
    (n := 7009) (by decide +kernel) point7009

private def entries7201 : List Nat := [
    48, 16, 70704, 48, 4656, 128240, 48, 240, 48, 6320, 1584, 48, 178, 561, 48, 48,
    48, 18, 435, 48, 48, 48, 22068, 49, 48, 17, 20, 51, 176, 48, 39536, 48,
    18, 177, 48, 48, 48, 432, 48, 50, 49, 20, 51, 54, 245, 48, 242, 49,
    176, 16, 9072, 48, 2480, 48, 33072, 176, 48, 560, 48, 18, 49, 176, 432, 48,
    4272, 624, 48, 23664, 48, 50, 49, 20, 51, 240, 48, 240, 48, 18, 241, 48,
    48, 48, 242, 5041, 48, 16, 48, 944, 48, 42096, 31920, 48, 240, 48, 176, 432]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point7201 : Valid 7201 ⟨7201, 7202, []⟩ :=
  replay_sound entries7201 (s := ⟨7103, 7104, [7106, 7105]⟩) (t := ⟨7201, 7202, []⟩)
    (n := 7105) (by decide +kernel) point7105

private def entries7297 : List Nat := [
    48, 11316, 49, 48, 17, 20, 51, 1584, 48, 1712, 48, 176, 48, 240, 1520, 48,
    176, 48, 816, 624, 48, 5552, 48, 1776, 176, 48, 18, 433, 48, 48, 48, 33264,
    48, 50, 49, 240, 1584, 48, 1776, 1136, 48, 2160, 48, 50, 49, 566, 19, 16,
    49, 816, 48, 240, 48, 18032, 242, 5617, 48, 122736, 50, 49, 117104, 16, 48, 176,
    240, 48, 560, 48, 176, 432, 48, 816, 48, 3632, 18, 177, 48, 5362, 12721, 2160,
    48, 176, 48, 18, 49, 180, 51, 54, 181, 48, 176, 244, 49, 48, 17, 176]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point7297 : Valid 7297 ⟨7295, 7298, []⟩ :=
  replay_sound entries7297 (s := ⟨7201, 7202, []⟩) (t := ⟨7295, 7298, []⟩)
    (n := 7201) (by decide +kernel) point7201

private def entries7393 : List Nat := [
    51312, 48, 240, 45360, 48, 624, 48, 560, 18, 32817, 48, 240, 38192, 560, 48, 1520,
    48, 944, 562, 1585, 48, 178, 241, 1712, 48, 13618, 51441, 48, 16, 48, 1584, 48,
    176, 52, 17, 48, 817, 48, 48, 48, 240, 48, 50, 49, 20, 51, 240, 48,
    432, 48, 176, 48, 161072, 240, 48, 1776, 48, 240, 176, 48, 432, 48, 1136, 176,
    48, 18, 40883, 48, 48, 48, 240, 48, 17456, 4400, 48, 46642, 433, 48, 48, 48,
    25904, 48, 2160, 3120, 48, 3824, 48, 240, 17712, 48, 37680, 48, 18, 49, 30192, 176]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point7393 : Valid 7393 ⟨7393, 7394, []⟩ :=
  replay_sound entries7393 (s := ⟨7295, 7298, []⟩) (t := ⟨7393, 7394, []⟩)
    (n := 7297) (by decide +kernel) point7297

private def entries7489 : List Nat := [
    48, 176, 1712, 48, 2352, 48, 176, 26672, 48, 4656, 48, 18, 49, 240, 10416, 48,
    1520, 79856, 48, 176, 48, 1392, 432, 48, 4660, 17, 48, 49, 176, 9840, 48, 18416,
    176, 48, 178, 27121, 48, 16, 48, 432, 48, 18, 49, 240, 33264, 48, 240, 18,
    51, 10544, 48, 176, 562, 945, 48, 16, 18, 49, 1776, 50, 21, 628, 49, 48,
    48, 16752, 176, 8880, 48, 244, 17, 48, 49, 1776, 62064, 48, 240, 16304, 48, 176,
    48, 29744, 137136, 48, 176, 48, 15024, 52, 17, 48, 177, 48, 48, 48, 3634, 561]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point7489 : Valid 7489 ⟨7489, 7488, [7489, 7490]⟩ :=
  replay_sound entries7489 (s := ⟨7393, 7394, []⟩) (t := ⟨7489, 7488, [7489, 7490]⟩)
    (n := 7393) (by decide +kernel) point7393

private def entries7585 : List Nat := [
    48, 16, 48, 11312, 48, 20592, 560, 48, 944, 48, 4976, 3696, 48, 432, 48, 1712,
    1136, 48, 240, 48, 18, 49, 13616, 240, 48, 816, 18, 41841, 48, 42800, 432, 240,
    48, 53232, 48, 176, 19376, 48, 40304, 48, 176, 18, 561, 48, 176, 122736, 434, 177,
    48, 16, 624, 4656, 48, 176, 48, 50, 49, 180, 51, 16, 48, 176, 48, 63984,
    48, 240, 176, 48, 23792, 48, 3824, 432, 48, 164592, 48, 18416, 2736, 48, 816, 48,
    560, 178, 27057, 48, 432, 6320, 240, 48, 432, 48, 50, 49, 624, 1520, 48, 18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point7585 : Valid 7585 ⟨7587, 7585, [7587]⟩ :=
  replay_sound entries7585 (s := ⟨7489, 7488, [7489, 7490]⟩) (t := ⟨7587, 7585, [7587]⟩)
    (n := 7489) (by decide +kernel) point7489

private def entries7681 : List Nat := [
    49, 56880, 176, 48, 176, 816, 48, 240, 48, 176, 24816, 48, 32432, 48, 7152, 560,
    48, 176, 48, 50, 49, 240, 16, 48, 240, 3632, 48, 242, 179, 48, 48, 16,
    18, 945, 48, 48, 48, 240, 48, 50, 49, 1520, 50, 12145, 48, 48, 48, 41712,
    48, 50, 49, 432, 16, 48, 240, 946, 51, 16, 48, 38000, 8306, 433, 48, 240,
    43056, 90480, 48, 626, 177, 48, 16, 48, 102706, 177, 48, 48, 48, 624, 48, 432,
    18, 177, 48, 242, 9457, 54, 15027, 48, 433, 48, 48, 48, 240, 48, 3056, 176]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point7681 : Valid 7681 ⟨7681, 7682, []⟩ :=
  replay_sound entries7681 (s := ⟨7587, 7585, [7587]⟩) (t := ⟨7681, 7682, []⟩)
    (n := 7585) (by decide +kernel) point7585

private def entries7777 : List Nat := [
    48, 2484, 49, 48, 17, 176, 240, 48, 18, 49, 240, 58736, 48, 240, 2352, 48,
    8304, 48, 6512, 1520, 48, 39536, 48, 6896, 432, 48, 240, 48, 5040, 10736, 48, 624,
    48, 7280, 1392, 48, 560, 48, 176, 626, 433, 48, 28400, 176, 36656, 48, 436, 49,
    48, 17, 20, 51, 16496, 48, 14064, 48, 176, 48, 136560, 18, 51, 176, 48, 4402,
    49, 176, 432, 48, 816, 176, 48, 944, 48, 560, 1712, 48, 2480, 48, 50, 49,
    3056, 50, 181, 1712, 48, 17, 48, 13104, 50, 49, 1392, 16, 48, 3120, 240, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point7777 : Valid 7777 ⟨7777, 7778, []⟩ :=
  replay_sound entries7777 (s := ⟨7681, 7682, []⟩) (t := ⟨7777, 7778, []⟩)
    (n := 7681) (by decide +kernel) point7681

private def entries7873 : List Nat := [
    9200, 48, 240, 432, 48, 18, 177, 48, 48, 48, 58160, 48, 176, 2160, 48, 240,
    48, 624, 52, 17, 48, 433, 48, 48, 48, 176, 48, 1392, 131762, 51, 16, 48,
    175856, 176, 48, 4976, 48, 50160, 176, 48, 14000, 48, 1520, 45296, 48, 560, 48, 1136,
    40752, 48, 2160, 48, 6384, 240, 48, 816, 48, 50, 49, 624, 43824, 48, 3632, 86960,
    48, 6512, 48, 2352, 5360, 48, 240, 48, 176, 432, 48, 562, 177, 48, 48, 48,
    18, 561, 48, 48, 48, 176, 48, 240, 560, 48, 176, 48, 18, 49, 1136, 560]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point7873 : Valid 7873 ⟨7873, 7874, []⟩ :=
  replay_sound entries7873 (s := ⟨7777, 7778, []⟩) (t := ⟨7873, 7874, []⟩)
    (n := 7777) (by decide +kernel) point7777

private def entries7969 : List Nat := [
    48, 944, 176, 48, 240, 48, 432, 176, 48, 178, 819, 48, 48, 16, 18, 42481,
    48, 48, 48, 628, 49, 48, 17, 15920, 176, 48, 66096, 52, 17, 48, 241, 48,
    48, 48, 562, 10419, 16, 48, 48, 434, 177, 48, 48, 48, 624, 48, 176, 5552,
    48, 34162, 945, 48, 16, 48, 176, 48, 76656, 818, 177, 48, 1776, 24816, 944, 48,
    432, 48, 560, 176, 48, 2480, 48, 105264, 176, 48, 132272, 48, 240, 18, 53745, 48,
    6192, 432, 95666, 103473, 48, 16, 59120, 178, 241, 48, 946, 141745, 2160, 48, 5936, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point7969 : Valid 7969 ⟨7969, 7970, []⟩ :=
  replay_sound entries7969 (s := ⟨7873, 7874, []⟩) (t := ⟨7969, 7970, []⟩)
    (n := 7873) (by decide +kernel) point7873

private def entries8065 : List Nat := [
    50, 49, 560, 432, 48, 18, 49, 22512, 176, 48, 176, 90672, 48, 1392, 48, 176,
    944, 48, 60656, 48, 48624, 624, 48, 176, 48, 153776, 432, 48, 176, 48, 624, 240,
    48, 1394, 2737, 48, 48, 48, 560, 48, 50, 49, 176, 16, 48, 816, 1776, 48,
    240, 48, 72944, 242, 51, 624, 48, 16, 18, 132657, 48, 2160, 50, 49, 240, 47984,
    48, 240, 434, 1393, 48, 816, 50, 49, 624, 16, 48, 176, 52, 179, 16, 48,
    240, 48, 48, 42480, 48, 21104, 146480, 48, 176, 48, 50, 49, 20, 51, 54, 3061]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point8065 : Valid 8065 ⟨8065, 8060, [8065, 8066, 8063, 8064, 8061, 8062]⟩ :=
  replay_sound entries8065 (s := ⟨7969, 7970, []⟩) (t := ⟨8065, 8060, [8065, 8066, 8063, 8064, 8061, 8062]⟩)
    (n := 7969) (by decide +kernel) point7969

private def entries8161 : List Nat := [
    48, 240, 816, 48, 50, 49, 176, 16, 48, 50, 49, 176, 69936, 48, 18, 49,
    16752, 4272, 48, 2736, 240, 48, 560, 48, 1136, 31152, 48, 178, 119281, 48, 48, 48,
    816, 48, 432, 36336, 48, 240, 48, 50, 49, 3824, 176, 48, 176, 1520, 48, 18,
    177, 48, 48, 48, 178740, 49, 48, 17, 816, 9072, 48, 560, 1584, 48, 176, 48,
    73520, 93680, 48, 240, 48, 50, 49, 176, 50, 99441, 48, 48, 48, 2352, 48, 50,
    49, 18864, 16, 48, 240, 816, 48, 22896, 48, 624, 560, 48, 432, 48, 114800, 1392]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point8161 : Valid 8161 ⟨8161, 8162, []⟩ :=
  replay_sound entries8161 (s := ⟨8065, 8060, [8065, 8066, 8063, 8064, 8061, 8062]⟩) (t := ⟨8161, 8162, []⟩)
    (n := 8065) (by decide +kernel) point8065

private def entries8257 : List Nat := [
    48, 1136, 48, 50, 49, 20, 51, 54, 245, 48, 176, 18, 177, 48, 48, 48,
    2736, 48, 176, 434, 3121, 48, 16, 41840, 1520, 48, 176, 48, 1136, 3632, 48, 176,
    48, 50, 49, 624, 240, 48, 3696, 176, 48, 18, 241, 48, 48, 48, 1520, 48,
    10544, 6384, 48, 115376, 48, 18, 49, 432, 1136, 48, 37296, 91952, 48, 59312, 48, 50,
    49, 68016, 1776, 48, 560, 6384, 48, 9840, 48, 240, 560, 48, 33396, 49, 48, 17,
    944, 560, 48, 176, 624, 48, 2352, 48, 1392, 18, 177, 48, 137266, 241, 54, 14963]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point8257 : Valid 8257 ⟨8257, 8254, [8257, 8260, 8255, 8256]⟩ :=
  replay_sound entries8257 (s := ⟨8161, 8162, []⟩) (t := ⟨8257, 8254, [8257, 8260, 8255, 8256]⟩)
    (n := 8161) (by decide +kernel) point8161

private def entries8353 : List Nat := [
    48, 1585, 48, 48, 48, 1136, 48, 51312, 176, 48, 1712, 48, 5552, 176, 48, 240,
    48, 5616, 242, 625, 48, 16752, 816, 7280, 48, 1520, 48, 119792, 240, 48, 178, 241,
    48, 48, 48, 18, 8113, 48, 48, 48, 3632, 48, 50, 49, 1712, 176, 48, 176,
    6320, 48, 18, 177, 48, 48, 48, 244, 49, 48, 17, 10544, 50, 241, 48, 48,
    48, 176, 48, 90416, 36656, 48, 624, 48, 50, 49, 176, 50, 105073, 48, 48, 48,
    1584, 48, 3056, 240, 48, 1714, 4081, 48, 16, 48, 172592, 48, 74736, 2736, 48, 18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point8353 : Valid 8353 ⟨8355, 8353, [8355]⟩ :=
  replay_sound entries8353 (s := ⟨8257, 8254, [8257, 8260, 8255, 8256]⟩) (t := ⟨8355, 8353, [8355]⟩)
    (n := 8257) (by decide +kernel) point8257

private def entries8449 : List Nat := [
    1777, 48, 48, 48, 240, 48, 624, 432, 48, 816, 48, 18, 49, 3120, 176, 48,
    176, 240, 48, 432, 48, 176, 2160, 48, 560, 48, 1520, 131760, 48, 176, 48, 50,
    49, 816, 16, 48, 432, 12144, 48, 3122, 179, 48, 48, 16, 18, 30897, 48, 48,
    48, 178, 241, 48, 16, 48, 562, 625, 48, 48, 48, 944, 48, 560, 816, 48,
    178, 3633, 48, 16, 48, 1522, 243, 48, 48, 16, 1392, 48, 50, 49, 432, 16,
    48, 176, 4658, 35761, 48, 16, 176, 2352, 48, 240, 48, 5936, 30384, 48, 176, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point8449 : Valid 8449 ⟨8449, 8450, []⟩ :=
  replay_sound entries8449 (s := ⟨8355, 8353, [8355]⟩) (t := ⟨8449, 8450, []⟩)
    (n := 8353) (by decide +kernel) point8353

private def entries8545 : List Nat := [
    10800, 624, 48, 176, 48, 1136, 240, 48, 560, 48, 240, 176, 48, 17456, 48, 50,
    49, 176, 50, 23217, 48, 48, 48, 240, 48, 50, 49, 2160, 16, 48, 11184, 178,
    625, 48, 16, 944, 1712, 48, 18, 241, 48, 48, 48, 434, 561, 48, 16, 48,
    2864, 48, 176, 6192, 48, 8112, 48, 176, 432, 48, 1138, 243, 16, 48, 48, 176,
    48, 4272, 137264, 48, 176, 48, 5360, 18, 51, 176, 48, 944, 176, 48, 240, 48,
    1584, 176, 48, 624, 48, 432, 18, 102193, 48, 560, 1584, 240, 48, 2480, 48, 240]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point8545 : Valid 8545 ⟨8545, 8546, []⟩ :=
  replay_sound entries8545 (s := ⟨8449, 8450, []⟩) (t := ⟨8545, 8546, []⟩)
    (n := 8449) (by decide +kernel) point8449

private def entries8641 : List Nat := [
    944, 48, 18, 188401, 48, 48, 48, 7344, 48, 1136, 562, 241, 48, 16, 18, 49,
    163062, 51, 176, 49, 176, 48, 244, 49, 48, 17, 2480, 5040, 48, 240, 432, 48,
    176, 48, 50, 49, 1776, 16, 48, 50, 49, 20, 51, 54, 181, 48, 176, 432,
    48, 1712, 176, 48, 816, 48, 560, 1136, 48, 3124, 17, 48, 49, 560, 50, 21,
    1584, 48, 49, 48, 83696, 624, 6192, 48, 4080, 48, 11696, 242, 51, 54, 561, 48,
    51, 16, 240, 149424, 176, 1584, 48, 66096, 48, 176, 129458, 51, 176, 48, 16, 1584]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point8641 : Valid 8641 ⟨8641, 8642, []⟩ :=
  replay_sound entries8641 (s := ⟨8545, 8546, []⟩) (t := ⟨8641, 8642, []⟩)
    (n := 8545) (by decide +kernel) point8545

private def entries8737 : List Nat := [
    48, 176, 48, 3056, 1138, 177, 48, 16, 2160, 432, 48, 185840, 48, 50, 49, 176,
    16, 48, 240, 176, 48, 432, 48, 18, 49, 3696, 25904, 48, 5616, 1520, 48, 141104,
    48, 50, 49, 27824, 176, 48, 432, 240, 48, 18, 4465, 48, 48, 48, 624, 48,
    50, 49, 20, 51, 176, 48, 4400, 48, 240, 48, 176, 1136, 48, 6320, 48, 188784,
    66032, 48, 176, 48, 18, 49, 240, 5616, 48, 240, 65456, 48, 944, 48, 50, 49,
    176, 1584, 48, 18, 49, 176, 816, 48, 50, 49, 10224, 16, 48, 27824, 191024, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point8737 : Valid 8737 ⟨8737, 8738, []⟩ :=
  replay_sound entries8737 (s := ⟨8641, 8642, []⟩) (t := ⟨8737, 8738, []⟩)
    (n := 8641) (by decide +kernel) point8641

private def entries8833 : List Nat := [
    432, 48, 8304, 178, 51, 59696, 48, 16, 165104, 48, 560, 48, 432, 33392, 48, 28594,
    3635, 48, 48, 16, 18, 177, 48, 48, 48, 818, 177, 48, 16, 48, 1520, 48,
    624, 57264, 48, 176, 48, 5040, 75632, 48, 176, 48, 50, 49, 31920, 50, 561, 48,
    48, 48, 117296, 48, 944, 176, 48, 178, 243, 16, 48, 48, 191218, 241, 48, 48,
    48, 18, 103539, 48, 48, 48, 432, 48, 816, 624, 48, 240, 48, 11312, 818, 5937,
    48, 1392, 624, 18, 51, 1584, 48, 2160, 25584, 48, 560, 48, 176, 122352, 48, 1584]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point8833 : Valid 8833 ⟨8833, 8834, []⟩ :=
  replay_sound entries8833 (s := ⟨8737, 8738, []⟩) (t := ⟨8833, 8834, []⟩)
    (n := 8737) (by decide +kernel) point8737

private def entries8929 : List Nat := [
    48, 50, 49, 244, 51, 16, 48, 42992, 48, 176, 48, 50672, 1712, 48, 125232, 48,
    9840, 176, 48, 53744, 48, 19056, 176, 48, 178, 2865, 48, 48, 48, 816, 48, 560,
    432, 48, 240, 48, 2736, 10544, 48, 1392, 48, 4080, 177776, 48, 3632, 48, 39024, 240,
    48, 432, 48, 240, 178, 2353, 48, 16, 176, 52, 17, 48, 3825, 48, 48, 48,
    240, 48, 50, 49, 944, 50, 437, 176, 48, 17, 48, 560, 48752, 11312, 48, 54,
    433, 48, 17, 176, 27697, 52, 179, 10416, 624, 18, 21, 1396, 49, 48, 48, 240]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point8929 : Valid 8929 ⟨8929, 8930, []⟩ :=
  replay_sound entries8929 (s := ⟨8833, 8834, []⟩) (t := ⟨8929, 8930, []⟩)
    (n := 8833) (by decide +kernel) point8833

private def entries9025 : List Nat := [
    50, 49, 20, 51, 2352, 48, 240, 48, 41904, 48, 50, 49, 432, 16, 48, 102320,
    816, 48, 2354, 2737, 48, 48, 48, 240, 48, 176, 9200, 48, 35506, 177, 48, 16,
    48, 562, 30577, 48, 48, 48, 176, 48, 240, 3120, 48, 176, 48, 624, 560, 48,
    5040, 48, 18, 49, 176, 560, 48, 3632, 176, 48, 14832, 48, 50, 49, 20, 51,
    816, 48, 20400, 48, 30896, 48, 240, 43632, 48, 133040, 48, 5360, 3824, 48, 180, 17,
    48, 49, 432, 944, 48, 120752, 624, 48, 75696, 48, 176, 240, 48, 944, 48, 176]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point9025 : Valid 9025 ⟨9025, 9026, []⟩ :=
  replay_sound entries9025 (s := ⟨8929, 8930, []⟩) (t := ⟨9025, 9026, []⟩)
    (n := 8929) (by decide +kernel) point8929

private def entries9121 : List Nat := [
    17456, 48, 432, 48, 146864, 1712, 48, 176, 48, 1584, 19952, 48, 176, 48, 432, 2864,
    48, 2736, 48, 1584, 176, 48, 1776, 48, 560, 176, 48, 4272, 48, 240, 23858, 115633,
    48, 818, 2161, 2864, 48, 242, 4977, 48, 16, 48, 240, 48, 3824, 49392, 48, 18,
    817, 48, 48, 48, 9584, 48, 50, 49, 560, 176, 48, 176, 432, 48, 18, 177,
    48, 48, 48, 64180, 49, 48, 17, 202160, 1712, 48, 6320, 60144, 48, 176, 48, 816,
    240, 48, 20402, 179, 16, 48, 48, 12144, 48, 432, 176, 48, 560, 48, 16496, 18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point9121 : Valid 9121 ⟨9123, 9121, [9123]⟩ :=
  replay_sound entries9121 (s := ⟨9025, 9026, []⟩) (t := ⟨9123, 9121, [9123]⟩)
    (n := 9025) (by decide +kernel) point9025

private def entries9217 : List Nat := [
    241, 48, 86258, 51, 48, 180, 51, 240, 48, 178, 20785, 48, 52, 17, 57264, 49,
    48, 178, 51, 48, 240, 50, 945, 48, 48, 48, 624, 48, 176, 18, 241, 48,
    5360, 176, 432, 48, 816, 48, 22064, 560, 48, 176, 48, 50, 49, 436, 51, 16,
    48, 2480, 48, 432, 48, 44784, 176, 48, 1520, 48, 624, 176, 48, 6896, 48, 432,
    2352, 48, 6708, 17, 48, 49, 240, 101936, 48, 1392, 18, 561, 48, 624, 50, 49,
    20, 51, 54, 949, 48, 242, 49, 240, 16, 816, 48, 9776, 48, 176, 2736, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point9217 : Valid 9217 ⟨9217, 9218, []⟩ :=
  replay_sound entries9217 (s := ⟨9123, 9121, [9123]⟩) (t := ⟨9217, 9218, []⟩)
    (n := 9121) (by decide +kernel) point9121

private def entries9313 : List Nat := [
    10224, 48, 176, 240, 48, 18, 241, 48, 48, 48, 176, 48, 624, 432, 48, 176,
    48, 560, 129392, 48, 240, 48, 4272, 176, 48, 432, 48, 50, 49, 176, 2352, 48,
    4400, 53234, 1521, 48, 624, 240, 18, 1137, 48, 6896, 432, 8304, 48, 20592, 48, 18,
    49, 560, 141104, 48, 50, 49, 624, 16, 48, 1520, 240, 48, 944, 48, 176, 84146,
    51, 107184, 48, 16, 18, 37425, 48, 176, 26672, 2352, 48, 176, 48, 5040, 2736, 48,
    176, 48, 4464, 432, 48, 560, 48, 3056, 176, 48, 182960, 48, 240, 176, 48, 8112]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point9313 : Valid 9313 ⟨9313, 9314, []⟩ :=
  replay_sound entries9313 (s := ⟨9217, 9218, []⟩) (t := ⟨9313, 9314, []⟩)
    (n := 9217) (by decide +kernel) point9217

private def entries9409 : List Nat := [
    48, 85296, 16112, 48, 432, 48, 50, 49, 90480, 125936, 48, 93872, 178, 945, 48, 1520,
    432, 1136, 48, 146864, 48, 2160, 3632, 48, 1584, 48, 240, 123824, 48, 18, 177, 48,
    48, 48, 1584, 48, 176, 3120, 48, 624, 48, 18, 49, 2480, 1776, 48, 50, 49,
    240, 16, 48, 3120, 52, 819, 16, 48, 54, 9459, 48, 625, 1392, 16, 176, 48,
    240, 48, 176880, 242, 561, 48, 16, 624, 31856, 48, 432, 48, 67440, 240, 48, 816,
    48, 240, 7152, 48, 242, 945, 48, 48, 48, 2864, 48, 432, 18, 241, 48, 560]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point9409 : Valid 9409 ⟨9409, 9410, []⟩ :=
  replay_sound entries9409 (s := ⟨9313, 9314, []⟩) (t := ⟨9409, 9410, []⟩)
    (n := 9313) (by decide +kernel) point9313

private def entries9505 : List Nat := [
    176, 13232, 48, 45744, 48, 176, 33264, 48, 64176, 48, 560, 18, 177, 48, 52, 4273,
    240, 49, 48, 16, 18, 49, 1136, 50, 625, 48, 48, 48, 84720, 48, 2352, 176,
    48, 3632, 48, 121136, 240, 48, 18, 945, 48, 48, 48, 3698, 181, 2736, 48, 49,
    48, 16, 5936, 944, 48, 240, 48, 50, 49, 41844, 51, 16, 48, 178, 164977, 48,
    16, 176, 240, 48, 28592, 48, 176, 18, 51, 176, 48, 240, 434, 177, 48, 16,
    38064, 52, 17, 48, 627, 48, 48, 48, 3056, 48, 1712, 176, 48, 244, 17, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point9505 : Valid 9505 ⟨9503, 9505, [9507]⟩ :=
  replay_sound entries9505 (s := ⟨9409, 9410, []⟩) (t := ⟨9503, 9505, [9507]⟩)
    (n := 9409) (by decide +kernel) point9409

private def entries9601 : List Nat := [
    49, 176, 50, 241, 48, 48, 48, 2480, 48, 50, 49, 20, 51, 1392, 48, 432,
    48, 18, 561, 48, 48, 48, 4464, 48, 5552, 240, 48, 432, 48, 41456, 178, 51,
    432, 48, 16, 27120, 48, 7280, 48, 176, 8306, 241, 48, 16, 432, 1392, 48, 176,
    48, 50, 49, 17456, 16, 48, 6320, 240, 48, 198514, 241, 48, 48, 48, 560, 48,
    18864, 176, 48, 34416, 48, 88880, 1712, 48, 240, 48, 46320, 4464, 48, 944, 48, 1392,
    22896, 48, 178, 625, 48, 16, 48, 14832, 48, 240, 90992, 48, 1776, 48, 35504, 16944]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point9601 : Valid 9601 ⟨9601, 9602, []⟩ :=
  replay_sound entries9601 (s := ⟨9503, 9505, [9507]⟩) (t := ⟨9601, 9602, []⟩)
    (n := 9505) (by decide +kernel) point9505

private def entries9697 : List Nat := [
    48, 2864, 48, 176, 52, 4657, 48, 17, 48, 48, 48, 1776, 48, 25776, 240, 48,
    176, 48, 432, 626, 177, 48, 16, 44400, 52080, 48, 18, 4081, 48, 48, 48, 240,
    48, 816, 176, 48, 10544, 48, 624, 1520, 48, 18, 42801, 48, 48, 48, 626, 241,
    48, 16, 48, 178, 55, 80, 48, 17, 48, 101233, 48, 48, 48, 240, 48, 194544,
    432, 48, 6192, 48, 176, 137136, 48, 560, 48, 176, 18, 433, 48, 176, 240, 624,
    48, 176, 48, 1712, 3634, 177, 48, 240, 50, 49, 3056, 16, 48, 432, 176, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point9697 : Valid 9697 ⟨9697, 9698, []⟩ :=
  replay_sound entries9697 (s := ⟨9601, 9602, []⟩) (t := ⟨9697, 9698, []⟩)
    (n := 9601) (by decide +kernel) point9601

private def entries9793 : List Nat := [
    6704, 48, 19952, 176, 48, 17520, 48, 944, 11696, 48, 54, 177, 48, 17, 816, 433,
    624, 1138, 49, 560, 176, 48, 36272, 10416, 48, 1136, 48, 50, 49, 1776, 240, 48,
    10736, 240, 48, 18, 177, 48, 48, 48, 1520, 48, 176, 816, 48, 46512, 48, 3120,
    2160, 48, 176, 48, 50, 49, 53748, 51, 16, 48, 52, 561, 48, 17, 48, 48,
    48, 624, 48, 240, 176, 48, 178, 629, 54, 561, 48, 16, 48, 6386, 49, 244,
    51, 432, 48, 18, 6193, 48, 2160, 50, 49, 240, 816, 48, 560, 9776, 48, 3824]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point9793 : Valid 9793 ⟨9793, 9794, []⟩ :=
  replay_sound entries9793 (s := ⟨9697, 9698, []⟩) (t := ⟨9793, 9794, []⟩)
    (n := 9697) (by decide +kernel) point9697

private def entries9889 : List Nat := [
    48, 624, 1136, 48, 12080, 48, 176, 91824, 48, 240, 48, 176, 148080, 48, 18, 435,
    48, 48, 48, 176, 48, 2736, 240, 48, 176, 48, 240, 560, 48, 432, 48, 50,
    49, 176, 16, 48, 10800, 176, 48, 240, 48, 1520, 624, 48, 18, 433, 48, 48,
    48, 1584, 48, 624, 2160, 48, 178, 241, 48, 48, 48, 1584, 48, 50, 49, 16112,
    16, 48, 4272, 178, 51, 16, 48, 432, 52, 17, 48, 625, 48, 48, 48, 14002,
    821, 240, 48, 49, 48, 16, 18, 49, 432, 41904, 48, 4656, 624, 48, 240, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point9889 : Valid 9889 ⟨9889, 9890, []⟩ :=
  replay_sound entries9889 (s := ⟨9793, 9794, []⟩) (t := ⟨9889, 9890, []⟩)
    (n := 9793) (by decide +kernel) point9793

private def entries9985 : List Nat := [
    15920, 176, 48, 86064, 48, 560, 176, 48, 432, 48, 816, 240, 48, 1712, 48, 240,
    55472, 48, 2736, 48, 432, 178, 12145, 48, 3122, 25713, 1136, 48, 240, 48, 50, 49,
    23856, 432, 48, 18, 49, 67184, 176, 48, 176, 2352, 48, 1586, 177, 48, 16, 48,
    560, 48, 18, 49, 1392, 4272, 48, 50, 49, 2864, 16, 48, 62192, 211632, 48, 816,
    48, 18, 49, 176, 50, 179, 48, 48, 48, 178, 2865, 48, 16, 48, 432, 48,
    3824, 32240, 48, 240, 48, 560, 816, 48, 164336, 48, 50, 49, 69936, 240, 48, 432]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point9985 : Valid 9985 ⟨9985, 9986, []⟩ :=
  replay_sound entries9985 (s := ⟨9889, 9890, []⟩) (t := ⟨9985, 9986, []⟩)
    (n := 9889) (by decide +kernel) point9889

private def entries10081 : List Nat := [
    240, 48, 1136, 48, 240, 18, 51, 180, 241, 48, 560, 48, 242, 177, 48, 48,
    48, 240, 48, 50, 49, 560, 16, 48, 944, 2482, 177, 48, 16, 1136, 5360, 48,
    40752, 48, 240, 176, 48, 3632, 48, 24752, 176, 48, 178, 1393, 48, 48, 48, 44016,
    48, 8624, 2352, 48, 140016, 48, 4656, 240, 48, 432, 48, 1584, 20402, 19057, 48, 28400,
    624, 1520, 48, 4978, 433, 48, 16, 48, 240, 48, 176, 1136, 48, 18, 177, 48,
    48, 48, 54, 19, 16, 48, 13616, 111601, 176, 560, 25520, 48, 176, 48, 560, 2736]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point10081 : Valid 10081 ⟨10081, 10082, []⟩ :=
  replay_sound entries10081 (s := ⟨9985, 9986, []⟩) (t := ⟨10081, 10082, []⟩)
    (n := 9985) (by decide +kernel) point9985

private def entries10177 : List Nat := [
    48, 68336, 48, 1392, 176, 48, 240, 48, 4464, 176, 48, 71856, 48, 50, 49, 3828,
    51, 16, 48, 432, 48, 43632, 48, 240, 178, 16177, 48, 2864, 9200, 18, 433, 48,
    240, 50, 49, 20, 51, 61104, 48, 944, 48, 560, 48, 176, 240, 48, 214640, 48,
    176, 19632, 48, 15600, 48, 816, 11314, 177, 48, 8626, 2481, 20, 179, 48, 560, 50,
    49, 1584, 240, 48, 18, 49, 176, 240, 48, 9584, 176, 48, 178, 241, 48, 16,
    48, 1776, 48, 816, 30576, 48, 18, 50673, 48, 48, 48, 240, 48, 22064, 39536, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point10177 : Valid 10177 ⟨10177, 10178, []⟩ :=
  replay_sound entries10177 (s := ⟨10081, 10082, []⟩) (t := ⟨10177, 10178, []⟩)
    (n := 10081) (by decide +kernel) point10081

private def entries10273 : List Nat := [
    1776, 48, 18, 49, 13680, 624, 48, 2352, 18, 433, 48, 1136, 176, 560, 48, 944,
    48, 176, 1714, 51, 176, 48, 16, 18, 177, 48, 240, 624, 5936, 48, 176, 48,
    18, 49, 240, 432, 48, 50, 49, 176, 16, 48, 50, 49, 176, 560, 48, 72944,
    101616, 48, 240, 48, 1712, 18, 11313, 48, 818, 6385, 180, 53, 46320, 48, 176, 240,
    48, 944, 48, 240, 432, 48, 242, 181, 432, 48, 49, 48, 16, 176, 52, 17,
    48, 53, 4400, 48, 49, 48, 176, 560, 1522, 177, 48, 16, 2480, 560, 48, 176]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point10273 : Valid 10273 ⟨10273, 10274, []⟩ :=
  replay_sound entries10273 (s := ⟨10177, 10178, []⟩) (t := ⟨10273, 10274, []⟩)
    (n := 10177) (by decide +kernel) point10177

private def entries10369 : List Nat := [
    48, 240, 1776, 48, 9840, 48, 1136, 176, 48, 44722, 19953, 48, 48, 48, 80112, 48,
    83760, 1776, 48, 113904, 48, 50, 49, 240, 15216, 48, 18, 49, 117300, 51, 176, 48,
    19440, 48, 560, 48, 5936, 23792, 48, 240, 48, 944, 432, 48, 28784, 48, 176, 106544,
    48, 59312, 48, 176, 240, 48, 624, 48, 240, 8112, 48, 176, 48, 50, 49, 3120,
    16, 48, 50, 49, 20, 51, 54, 181, 48, 176, 1584, 48, 3120, 176, 48, 1136,
    48, 50, 49, 106416, 432, 48, 240, 7152, 48, 18, 945, 48, 48, 48, 178, 178353]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point10369 : Valid 10369 ⟨10369, 10368, [10369, 10370]⟩ :=
  replay_sound entries10369 (s := ⟨10273, 10274, []⟩) (t := ⟨10369, 10368, [10369, 10370]⟩)
    (n := 10273) (by decide +kernel) point10273

private def entries10465 : List Nat := [
    48, 16, 48, 1778, 40753, 48, 48, 48, 624, 48, 1136, 240, 48, 20784, 48, 176,
    1392, 48, 13680, 48, 176, 432, 48, 5616, 48, 207536, 18, 177, 48, 9072, 816, 4080,
    48, 176, 48, 191472, 242, 22833, 48, 176, 624, 176, 48, 560, 48, 240, 176, 48,
    4400, 48, 432, 2354, 51, 816, 48, 16, 944, 48, 240, 48, 816, 2160, 48, 44784,
    48, 5616, 434, 229425, 48, 178, 1393, 21104, 48, 434, 241, 48, 16, 48, 1712, 48,
    176, 624, 48, 816, 48, 176, 560, 48, 17522, 625, 48, 16, 48, 176, 48, 18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point10465 : Valid 10465 ⟨10467, 10465, [10467]⟩ :=
  replay_sound entries10465 (s := ⟨10369, 10368, [10369, 10370]⟩) (t := ⟨10467, 10465, [10467]⟩)
    (n := 10369) (by decide +kernel) point10369

private def entries10561 : List Nat := [
    49, 240, 25584, 48, 50, 49, 4656, 16, 48, 1392, 176, 48, 432, 48, 200816, 176,
    48, 240, 48, 50, 49, 13232, 16, 48, 432, 242, 561, 48, 16, 18, 49, 240,
    176, 48, 240, 624, 48, 215600, 48, 17840, 816, 48, 2864, 48, 113072, 6704, 48, 240,
    48, 176, 3824, 48, 119664, 48, 176, 52, 433, 48, 17, 48, 48, 48, 176, 48,
    240, 2160, 48, 176, 48, 50, 49, 432, 944, 48, 6704, 176, 48, 219120, 48, 31856,
    176, 48, 432, 48, 1584, 240, 48, 37296, 48, 12080, 72240, 48, 18, 1585, 48, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point10561 : Valid 10561 ⟨10561, 10562, []⟩ :=
  replay_sound entries10561 (s := ⟨10467, 10465, [10467]⟩) (t := ⟨10561, 10562, []⟩)
    (n := 10465) (by decide +kernel) point10465

private def entries10657 : List Nat := [
    48, 5040, 48, 432, 7280, 48, 240, 48, 9072, 74160, 48, 18, 3057, 48, 48, 48,
    1140, 49, 48, 17, 240, 432, 48, 176, 168176, 48, 3632, 48, 1712, 18, 177, 48,
    97776, 166896, 121200, 48, 176, 48, 2736, 103152, 48, 18, 179, 48, 48, 48, 4658, 129457,
    48, 16, 48, 178, 241, 48, 48, 48, 18, 945, 48, 48, 48, 432, 48, 78512,
    4656, 48, 112880, 48, 1776, 41712, 48, 1520, 48, 432, 240, 48, 9202, 563, 16, 48,
    48, 119284, 17, 48, 49, 21748, 51, 432, 48, 1584, 48, 240, 48, 4976, 624, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point10657 : Valid 10657 ⟨10657, 10658, []⟩ :=
  replay_sound entries10657 (s := ⟨10561, 10562, []⟩) (t := ⟨10657, 10658, []⟩)
    (n := 10561) (by decide +kernel) point10561

private def entries10753 : List Nat := [
    176, 48, 88304, 1584, 48, 176, 48, 624, 240, 48, 2160, 48, 240, 176, 48, 242,
    35761, 48, 48, 48, 560, 48, 2736, 432, 48, 240, 48, 50, 49, 25520, 1392, 48,
    5360, 138032, 48, 432, 48, 816, 18, 113073, 48, 432, 240, 9840, 48, 5618, 2161, 48,
    48, 48, 1392, 48, 176, 18, 5553, 48, 240, 176, 129842, 817, 48, 16, 138992, 240,
    48, 176, 48, 50, 49, 19636, 51, 16, 48, 944, 48, 434, 36913, 48, 48, 48,
    240, 48, 50, 49, 176, 16, 48, 1136, 560, 48, 816, 48, 18, 49, 240, 1520]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point10753 : Valid 10753 ⟨10753, 10754, []⟩ :=
  replay_sound entries10753 (s := ⟨10657, 10658, []⟩) (t := ⟨10753, 10754, []⟩)
    (n := 10657) (by decide +kernel) point10657

private def entries10849 : List Nat := [
    48, 240, 9584, 48, 178, 7349, 624, 48, 49, 48, 16, 18, 49, 14064, 50, 819,
    48, 48, 48, 2736, 48, 176, 562, 31921, 48, 16, 176, 2352, 48, 560, 48, 240,
    18, 177, 48, 52, 433, 91056, 49, 48, 16, 18, 49, 180, 51, 624, 48, 176,
    48, 944, 48, 1520, 176, 48, 1712, 48, 7152, 75698, 51, 17076, 17, 48, 240, 48,
    1136, 48, 560, 13104, 48, 240, 48, 2352, 432, 48, 18, 1395, 48, 48, 48, 54,
    19, 16, 48, 6192, 177, 432, 2738, 49, 1776, 944, 48, 176, 14832, 48, 242, 2867]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point10849 : Valid 10849 ⟨10851, 10848, [10851, 10850]⟩ :=
  replay_sound entries10849 (s := ⟨10753, 10754, []⟩) (t := ⟨10851, 10848, [10851, 10850]⟩)
    (n := 10753) (by decide +kernel) point10753

private def entries10945 : List Nat := [
    16, 48, 48, 176, 48, 432, 1776, 48, 176, 48, 69680, 624, 48, 560, 48, 16112,
    176, 48, 562, 241, 48, 48, 48, 18, 28017, 48, 48, 48, 30576, 48, 5040, 9584,
    48, 818, 1395, 48, 48, 16, 18, 111153, 48, 48, 48, 57842, 9841, 48, 16, 48,
    2480, 48, 560, 178, 51, 944, 48, 16, 18, 241, 48, 432, 176, 624, 48, 432,
    48, 4080, 242, 177, 48, 1136, 1392, 240, 48, 176, 48, 240, 2480, 48, 242, 817,
    48, 48, 48, 4464, 48, 127856, 176, 48, 240, 48, 50, 49, 3120, 50, 2739, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point10945 : Valid 10945 ⟨10943, 10944, [10946, 10945]⟩ :=
  replay_sound entries10945 (s := ⟨10851, 10848, [10851, 10850]⟩) (t := ⟨10943, 10944, [10946, 10945]⟩)
    (n := 10849) (by decide +kernel) point10849

private def entries11041 : List Nat := [
    48, 16, 52784, 48, 6192, 97904, 48, 178, 241, 48, 16, 48, 434, 817, 48, 48,
    48, 18, 21, 624, 48, 49, 48, 240, 176, 432, 48, 1586, 177, 48, 48, 48,
    60656, 48, 50, 49, 12336, 16, 48, 50, 49, 944, 10224, 48, 51312, 69682, 241, 48,
    176, 50, 49, 176, 16, 48, 432, 176, 48, 178, 561, 48, 48, 48, 50160, 48,
    240, 560, 48, 816, 48, 50, 49, 139056, 176, 48, 18, 49, 1520, 6320, 48, 624,
    1712, 48, 22832, 48, 92784, 48624, 48, 244, 17, 48, 49, 816, 90992, 48, 176, 432]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point11041 : Valid 11041 ⟨11041, 11042, []⟩ :=
  replay_sound entries11041 (s := ⟨10943, 10944, [10946, 10945]⟩) (t := ⟨11041, 11042, []⟩)
    (n := 10945) (by decide +kernel) point10945

private def entries11137 : List Nat := [
    48, 20720, 48, 50, 49, 3632, 50, 28401, 48, 48, 48, 176, 48, 1584, 5936, 48,
    432, 48, 27696, 176, 48, 1138, 1585, 48, 48, 48, 18, 433, 48, 48, 48, 44592,
    48, 624, 10736, 48, 240, 48, 67184, 12912, 48, 1136, 48, 560, 18, 155697, 48, 178,
    241, 54, 6899, 48, 433, 48, 48, 48, 1392, 48, 176, 111984, 48, 242, 177, 48,
    16, 48, 240, 48, 1136, 818, 177, 48, 52, 17, 6512, 49, 48, 131312, 12272, 16176,
    48, 2352, 48, 240, 176, 48, 432, 48, 50, 49, 176, 16, 48, 1712, 29744, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point11137 : Valid 11137 ⟨11137, 11138, []⟩ :=
  replay_sound entries11137 (s := ⟨11041, 11042, []⟩) (t := ⟨11137, 11138, []⟩)
    (n := 11041) (by decide +kernel) point11041

private def entries11233 : List Nat := [
    3120, 48, 3696, 5616, 48, 56880, 48, 432, 240, 48, 624, 48, 198896, 3122, 561, 48,
    16, 18, 49, 1136, 245936, 48, 247536, 193520, 48, 240, 48, 176, 1584, 48, 3632, 48,
    176, 242, 38641, 48, 176, 3824, 240, 48, 176, 48, 240, 15216, 48, 176, 48, 18,
    49, 432, 50, 561, 48, 48, 48, 240, 48, 816, 176, 48, 624, 48, 18, 49,
    3062, 51, 560, 49, 4272, 48, 26480, 48, 240, 1712, 48, 2864, 48, 432, 2160, 48,
    18, 159155, 48, 48, 48, 1780, 49, 48, 17, 20, 51, 176, 48, 240, 48, 560]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point11233 : Valid 11233 ⟨11233, 11234, []⟩ :=
  replay_sound entries11233 (s := ⟨11137, 11138, []⟩) (t := ⟨11233, 11234, []⟩)
    (n := 11137) (by decide +kernel) point11137

private def entries11329 : List Nat := [
    48, 176, 18, 27121, 48, 176, 2480, 19056, 48, 176, 48, 13680, 1586, 177, 48, 624,
    50, 49, 180, 51, 16, 48, 176, 48, 3636, 17, 48, 49, 176, 624, 48, 240,
    12720, 48, 242, 561, 48, 16, 48, 432, 48, 3632, 1392, 48, 240, 48, 624, 4976,
    48, 68336, 48, 50, 49, 69360, 1712, 48, 432, 944, 48, 1776, 48, 176, 43376, 48,
    33072, 48, 176, 560, 48, 36720, 48, 18, 49, 9456, 432, 48, 50, 49, 5040, 16,
    48, 13232, 240, 48, 9840, 48, 1712, 176, 48, 18, 5937, 48, 48, 48, 47984, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point11329 : Valid 11329 ⟨11329, 11330, []⟩ :=
  replay_sound entries11329 (s := ⟨11233, 11234, []⟩) (t := ⟨11329, 11330, []⟩)
    (n := 11233) (by decide +kernel) point11233

private def entries11425 : List Nat := [
    50, 49, 432, 560, 48, 3120, 242, 561, 48, 27504, 50, 49, 944, 16, 48, 8304,
    240, 48, 432, 48, 240, 3826, 625, 48, 52, 17, 25776, 49, 48, 144432, 176, 52,
    179, 16, 48, 240, 48, 48, 1584, 48, 106160, 7280, 48, 176, 48, 560, 23216, 48,
    176, 48, 240, 560, 48, 18, 179, 48, 48, 48, 169586, 2161, 48, 16, 48, 178,
    33265, 48, 48, 48, 18, 31153, 48, 48, 48, 624, 48, 50, 49, 432, 176, 48,
    18, 49, 5552, 624, 48, 50, 49, 3824, 16, 48, 1392, 1776, 48, 104816, 48, 176]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point11425 : Valid 11425 ⟨11425, 11426, []⟩ :=
  replay_sound entries11425 (s := ⟨11329, 11330, []⟩) (t := ⟨11425, 11426, []⟩)
    (n := 11329) (by decide +kernel) point11329

private def entries11521 : List Nat := [
    242, 3057, 48, 115376, 176, 240, 48, 948, 49, 48, 17, 20, 51, 54, 167285, 48,
    1712, 176, 48, 4080, 18, 241, 48, 176, 103472, 176, 48, 6194, 561, 48, 48, 48,
    18, 817, 48, 48, 48, 944, 48, 240, 4400, 48, 17712, 48, 27696, 178, 51, 240,
    48, 16, 432, 48, 8880, 48, 3824, 2354, 167601, 48, 16, 624, 240, 48, 18, 177,
    48, 48, 48, 432, 48, 176, 52, 46513, 48, 17, 48, 48, 48, 176, 48, 432,
    1520, 48, 176, 48, 50, 49, 55152, 240, 48, 10544, 176, 48, 3120, 48, 240, 176]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point11521 : Valid 11521 ⟨11521, 11522, []⟩ :=
  replay_sound entries11521 (s := ⟨11425, 11426, []⟩) (t := ⟨11521, 11522, []⟩)
    (n := 11425) (by decide +kernel) point11425

private def entries11617 : List Nat := [
    48, 560, 48, 25712, 624, 48, 180080, 48, 42992, 52, 17, 48, 5937, 48, 48, 48,
    1712, 48, 3056, 16496, 48, 816, 48, 2736, 5554, 1137, 48, 141744, 240, 432, 48, 5360,
    48, 176, 22064, 48, 624, 48, 176, 52, 17, 48, 177, 48, 48, 48, 176, 48,
    1584, 240, 48, 176, 48, 2864, 1394, 51, 176, 48, 16, 176, 48, 436, 49, 48,
    17, 176, 50, 66483, 48, 48, 16, 83696, 48, 91184, 816, 48, 1392, 48, 50, 49,
    240, 176, 48, 240, 3696, 48, 624, 48, 50, 49, 2868, 51, 16, 48, 23664, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point11617 : Valid 11617 ⟨11617, 11618, []⟩ :=
  replay_sound entries11617 (s := ⟨11521, 11522, []⟩) (t := ⟨11617, 11618, []⟩)
    (n := 11521) (by decide +kernel) point11521

private def entries11713 : List Nat := [
    240, 48, 176, 432, 48, 18, 177, 48, 48, 48, 5040, 48, 9776, 222896, 48, 176,
    48, 240, 52, 17, 48, 90481, 48, 48, 48, 4656, 48, 50, 49, 176, 6512, 48,
    432, 176, 48, 101040, 48, 50, 49, 240, 16, 48, 50, 49, 1584, 432, 48, 9776,
    178, 36721, 48, 944, 50, 49, 560, 16, 48, 2352, 242, 1521, 48, 16, 1712, 624,
    48, 2480, 48, 176, 240, 48, 1716, 49, 48, 17, 250032, 50, 3697, 48, 48, 48,
    176, 48, 1520, 5360, 48, 176, 48, 50, 49, 20, 51, 76784, 48, 176, 48, 18]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point11713 : Valid 11713 ⟨11715, 11713, [11715]⟩ :=
  replay_sound entries11713 (s := ⟨11617, 11618, []⟩) (t := ⟨11715, 11713, [11715]⟩)
    (n := 11617) (by decide +kernel) point11617

private def entries11809 : List Nat := [
    3121, 48, 48, 48, 944, 48, 240, 1392, 48, 16944, 48, 432, 34416, 48, 6192, 48,
    43632, 624, 48, 3056, 48, 20784, 78896, 48, 562, 1137, 48, 48, 48, 4272, 48, 560,
    55280, 48, 434, 177, 48, 16, 48, 626, 177, 48, 48, 48, 240, 48, 1776, 21104,
    48, 176, 48, 50, 49, 432, 240, 48, 18, 49, 240, 50, 241, 48, 48, 48,
    816, 48, 7344, 176, 48, 432, 48, 18, 49, 1398, 51, 52, 6517, 48, 19186, 49,
    20, 53, 4662, 179, 560, 48, 23792, 2160, 48, 4400, 48, 240, 198704, 48, 816, 48]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point11809 : Valid 11809 ⟨11809, 11810, []⟩ :=
  replay_sound entries11809 (s := ⟨11715, 11713, [11715]⟩) (t := ⟨11809, 11810, []⟩)
    (n := 11713) (by decide +kernel) point11713

private def entries11905 : List Nat := [
    1392, 2736, 48, 624, 48, 176, 45746, 51, 240, 48, 16, 35504, 48, 52788, 49, 48,
    17, 240, 12272, 48, 18, 49, 816, 1712, 48, 10800, 17840, 48, 194548, 49, 48, 17,
    176, 120624, 48, 624, 176, 48, 12720, 48, 11184, 16752, 48, 432, 48, 3632, 240, 48,
    1776, 48, 240, 816, 48, 1584, 48, 1392, 8304, 48, 2352, 48, 432, 38064, 48, 240,
    48, 18, 49, 21744, 176, 48, 176, 89264, 48, 19376, 48, 176, 624, 48, 5618, 241,
    48, 48, 48, 176, 48, 624, 34032, 48, 176, 48, 50, 49, 944, 181616, 48, 11696]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point11905 : Valid 11905 ⟨11905, 11906, []⟩ :=
  replay_sound entries11905 (s := ⟨11809, 11810, []⟩) (t := ⟨11905, 11906, []⟩)
    (n := 11809) (by decide +kernel) point11809

private def entries11917 : List Nat := [
    176, 48, 18, 22897, 48, 48, 48, 1136, 48, 28016, 52, 57]
set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private theorem point11917 : Valid 11917 ⟨11925, 11916, [11925, 11920]⟩ :=
  replay_sound entries11917 (s := ⟨11905, 11906, []⟩) (t := ⟨11925, 11916, [11925, 11920]⟩)
    (n := 11905) (by decide +kernel) point11905

theorem witness : ∃ U, Prefix 11917 11925 U := by
  obtain ⟨U, hp, _⟩ := point11917
  exact ⟨U, hp⟩
theorem earlier_within_bound : Before 11917 := by
  obtain ⟨_, _, _, hb⟩ := point11917
  exact hb

end A203077Cert


theorem A203077Cert.disproof : ¬ OMA.S_oeis_a203077.uniformBound := by
  intro hall
  obtain ⟨U, h⟩ := A203077Cert.witness
  have hb := (hall 11917 11925 U h).1
  omega
namespace OMA.S_oeis_a203077

/-- After every finite prefix there is a larger number that makes the sum of squares
odd and composite. In fact 5 can always be chosen as a proper divisor. -/
theorem extension (x M : Nat) : ∃ y, M < y ∧
    (x^2 + y^2) % 2 = 1 ∧ 5 < x^2 + y^2 ∧ 5 ∣ x^2 + y^2 := by
  let t := x + 2 * M + 3
  let y := 2 * x + 5 * t
  have hy : 3 ≤ y := by dsimp [y, t]; omega
  have hy2 : 3 * 3 ≤ y * y := Nat.mul_le_mul hy hy
  refine ⟨y, by dsimp [y, t]; omega, ?_, ?_, ?_⟩
  · have parity : y % 2 = (x + 1) % 2 := by dsimp [y, t]; omega
    rw [Nat.add_mod, Nat.pow_mod x 2 2, Nat.pow_mod y 2 2, parity]
    have px := Nat.mod_lt x (by decide : 0 < 2)
    have h : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases h with h | h
    · have h' : (x + 1) % 2 = 1 := by omega
      rw [h, h']
    · have h' : (x + 1) % 2 = 0 := by omega
      rw [h, h']
  · have hp : y ^ 2 = y * y := by simp [Nat.pow_succ]
    omega
  · refine ⟨x ^ 2 + 4 * x * t + 5 * t ^ 2, ?_⟩
    dsimp [y]
    grind only

/-- The used values of every prefix have a finite upper bound. -/
theorem used_bounded {n p : Nat} {U : Nat → Prop} (h : Prefix n p U) :
    ∃ M, ∀ k, U k → k ≤ M := by
  induction h with
  | first => exact ⟨1, fun k hk => Nat.le_of_eq hk⟩
  | @step n p x U h hx hfresh hcomp hmin ih =>
    obtain ⟨M, hb⟩ := ih
    refine ⟨max M x, ?_⟩
    intro k hk
    rcases hk with hk | rfl
    · exact Nat.le_trans (hb k hk) (Nat.le_max_left _ _)
    · exact Nat.le_max_right _ _

private def eligible (p : Nat) (U : Nat → Prop) (x : Nat) : Prop :=
  0 < x ∧ ¬ U x ∧ OddComposite (sumSquares p x)

private theorem eligible_exists {n p : Nat} {U : Nat → Prop} (h : Prefix n p U) :
    ∃ x, eligible p U x := by
  obtain ⟨M, hM⟩ := used_bounded h
  obtain ⟨x, hx, hodd, hlarge, k, hfactor⟩ := extension p M
  have hSq : sumSquares p x = p ^ 2 + x ^ 2 := by simp [sumSquares, Nat.pow_succ]
  refine ⟨x, by omega, fun hxU => ?_, ?_⟩
  · have := hM x hxU
    omega
  · rw [hSq]
    exact ⟨hodd, 5, k, by decide, by omega, hfactor⟩

/-- The greedy rule never gets stuck. Every valid prefix has a valid one-term extension. -/
theorem prefix_extends {n p : Nat} {U : Nat → Prop} (h : Prefix n p U) :
    ∃ x, Prefix (n+1) x (fun k => U k ∨ k = x) := by
  obtain ⟨c, hc⟩ := eligible_exists h
  induction c using Nat.strongRecOn with
  | ind c ih =>
    by_cases hs : ∃ j, j < c ∧ eligible p U j
    · obtain ⟨j, hj, hgood⟩ := hs
      exact ih j hj hgood
    · refine ⟨c, Prefix.step h hc.1 hc.2.1 hc.2.2 ?_⟩
      intro j hj hjc hfresh hcomp
      exact hs ⟨j, hjc, hj, hfresh, hcomp⟩

/-- All the successive prefixes, starting at any specified valid prefix. -/
noncomputable def extendedPrefix {n p : Nat} {U : Nat → Prop} (h : Prefix n p U) :
    (i : Nat) → {state : Nat × (Nat → Prop) // Prefix (n+i) state.1 state.2}
  | 0 => ⟨(p, U), h⟩
  | i + 1 =>
    let previous := extendedPrefix h i
    let hx := prefix_extends previous.property
    let x := Classical.choose hx
    ⟨(x, fun k => previous.val.2 k ∨ k = x), Classical.choose_spec hx⟩

/-- Each stage of this single infinite sequence satisfies the original greedy relation. -/
theorem entire_sequence_valid (i : Nat) :
    Prefix (1 + i) (extendedPrefix Prefix.first i).val.1 (extendedPrefix Prefix.first i).val.2 :=
  (extendedPrefix Prefix.first i).property

/-- The canonical one-based sequence. The unused zeroth argument is assigned zero. -/
noncomputable def sequenceTerm : Nat → Nat
  | 0 => 0
  | i + 1 => (extendedPrefix Prefix.first i).val.1

/-- A finite prefix certificate computes the corresponding term of the canonical
infinite sequence, regardless of how the certificate was constructed. -/
theorem sequenceTerm_of_prefix {n p : Nat} {U : Nat → Prop} (h : Prefix n p U) :
    sequenceTerm n = p := by
  cases n with
  | zero => cases h
  | succ i =>
    have hp : Prefix (i + 1) (extendedPrefix Prefix.first i).val.1
        (extendedPrefix Prefix.first i).val.2 := by
      simpa only [Nat.one_add] using entire_sequence_valid i
    exact (A203077Cert.prefix_unique hp h).1

end OMA.S_oeis_a203077

namespace A203077Cert
open OMA.S_oeis_a203077

theorem term_11917 : sequenceTerm 11917 = 11925 := by
  obtain ⟨U, h⟩ := witness
  exact sequenceTerm_of_prefix h

theorem first_violation :
    (sequenceTerm 11917 = 11925 ∧ 11917 + 6 < sequenceTerm 11917) ∧
    ∀ n, 0 < n → n < 11917 → sequenceTerm n ≤ n+6 ∧ n ≤ sequenceTerm n+6 := by
  refine ⟨⟨term_11917, by rw [term_11917]; decide⟩, ?_⟩
  intro n hn hlt
  cases n with
  | zero => omega
  | succ i =>
    have h : Prefix (i+1) (extendedPrefix Prefix.first i).val.1
        (extendedPrefix Prefix.first i).val.2 := by
      simpa only [Nat.one_add] using entire_sequence_valid i
    exact earlier_within_bound _ _ _ hlt h

end A203077Cert

#print axioms A203077Cert.disproof
#print axioms A203077Cert.term_11917
#print axioms A203077Cert.first_violation
