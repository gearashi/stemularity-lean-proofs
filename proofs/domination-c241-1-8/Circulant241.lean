module

public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The domination number of the circulant graph `C_241(1, 8)` is 50

TheoremDB P3836. Let `G` have vertex set `ℤ/241ℤ`, with `x` adjacent to `x ± 1` and `x ± 8`.
Determine the domination number of `G`.

* Upper bound: an explicit dominating set with 50 vertices.
* Lower bound: a set `D` with at most 49 vertices covers with total multiplicity at most
  `5 * 49 = 245 = 241 + 4`. So if `D` dominates, the total over-cover is at most 4, and some 28
  consecutive vertices are covered exactly once. Such a run forces the next 16 vertices to follow
  one of the five patterns "every fifth vertex" (`forced`, a finite check). Starting from such a
  window and going once round the circle with over-cover at most 4, one can never come back to the
  same window (`closed` and `noReturn`, a finite check on 674 window states).
-/

namespace Circulant241

open Finset

/-! ### The graph and the question -/

/-- Vertices of `ℤ/241ℤ`, with `x` adjacent to `x ± 1` and `x ± 8`. -/
def G : SimpleGraph (ZMod 241) where
  Adj x y := y = x + 1 ∨ y = x - 1 ∨ y = x + 8 ∨ y = x - 8
  symm := ⟨by
    rintro x y (h | h | h | h) <;> subst h <;> simp⟩
  loopless := ⟨by
    intro x h
    have h' : (0 : ZMod 241) = 1 ∨ (0 : ZMod 241) = -1 ∨ (0 : ZMod 241) = 8 ∨
        (0 : ZMod 241) = -8 := by
      rcases h with h | h | h | h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; left; linear_combination h
      · right; right; right; linear_combination h
    revert h'
    decide⟩

/-- The graph is Mathlib's circulant graph on `ℤ/241ℤ` with jumps `1` and `8`. -/
theorem G_eq_circulantGraph : G = SimpleGraph.circulantGraph ({1, 8} : Set (ZMod 241)) := by
  ext x y
  have hne : G.Adj x y → x ≠ y := fun h => h.ne
  have e1 : ∀ c : ZMod 241, x - y = c ↔ y = x - c := fun c =>
    ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  have e2 : ∀ c : ZMod 241, y - x = c ↔ y = x + c := fun c =>
    ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  simp only [SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, e1, e2]
  constructor
  · intro h
    refine ⟨hne h, ?_⟩
    rcases h with h | h | h | h <;> tauto
  · rintro ⟨-, (h | h) | (h | h)⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))

/-- `D` dominates `H`: every vertex is in `D` or adjacent to a member of `D`. -/
def IsDominating {V : Type*} (H : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, H.Adj v u

/-- The domination number: the least size of a dominating set. -/
noncomputable def dominationNumber {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, IsDominating H D ∧ D.card = k}

/-! ### Windows of a 0/1 sequence, packed into natural numbers -/

/-- `f i, …, f (i + k - 1)` as a binary number, `f i` being the leading digit. -/
def win (f : ℕ → Bool) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * win f i k + (f (i + k)).toNat

/-- Number of times the vertex `i + 8` is covered. -/
def ex (f : ℕ → Bool) (i : ℕ) : ℕ :=
  (f (i + 16)).toNat + (f (i + 9)).toNat + (f (i + 8)).toNat + (f (i + 7)).toNat + (f i).toNat

/-- The same number, read off a 17-digit window. -/
def cv (w : ℕ) : ℕ :=
  w % 2 + w / 128 % 2 + w / 256 % 2 + w / 512 % 2 + w / 65536 % 2

theorem win_succ_left (f : ℕ → Bool) (i k : ℕ) :
    win f i (k + 1) = 2 ^ k * (f i).toNat + win f (i + 1) k := by
  induction k with
  | zero => simp [win]
  | succ k ih =>
    rw [win, ih, win, pow_succ]
    have : i + (k + 1) = i + 1 + k := by ring
    rw [this]
    ring

theorem win_lt (f : ℕ → Bool) (i k : ℕ) : win f i k < 2 ^ k := by
  induction k with
  | zero => simp [win]
  | succ k ih =>
    rw [win, pow_succ]
    have := Bool.toNat_lt (f (i + k))
    omega

theorem win_div (f : ℕ → Bool) (i j m : ℕ) : win f i (j + m) / 2 ^ m = win f i j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← add_assoc, win]
    have := Bool.toNat_lt (f (i + (j + m)))
    have h : (2 * win f i (j + m) + (f (i + (j + m))).toNat) / 2 = win f i (j + m) := by omega
    rw [h, ih]

theorem win_digit (f : ℕ → Bool) (i j m : ℕ) :
    win f i (j + 1 + m) / 2 ^ m % 2 = (f (i + j)).toNat := by
  rw [win_div, win]
  have := Bool.toNat_lt (f (i + j))
  omega

theorem cv_win (f : ℕ → Bool) (i : ℕ) : cv (win f i 17) = ex f i := by
  have h0 := win_digit f i 16 0
  have h7 := win_digit f i 9 7
  have h8 := win_digit f i 8 8
  have h9 := win_digit f i 7 9
  have h16 := win_digit f i 0 16
  norm_num at h0 h7 h8 h9 h16
  simp only [cv, ex, h0, h7, h8, h9, h16]

theorem win_step (f : ℕ → Bool) (i : ℕ) :
    win f (i + 1) 16 = (2 * win f i 16 + (f (i + 16)).toNat) % 65536 := by
  have h1 : win f i 17 = 2 * win f i 16 + (f (i + 16)).toNat := rfl
  have h2 := win_succ_left f i 16
  have h3 := win_lt f (i + 1) 16
  norm_num at h2 h3
  rw [← h1, h2]
  omega

/-! ### Finite check 1: 28 vertices in a row covered exactly once force the pattern -/

/-- The five windows of "every fifth vertex". -/
def isP (s : ℕ) : Bool :=
  Nat.beq s 33825 || Nat.beq s 16912 || Nat.beq s 8456 || Nat.beq s 4228 || Nat.beq s 2114

/-- Every way to go on for `n` steps with each vertex covered exactly once ends in `isP`. -/
def chk : ℕ → ℕ → Bool
  | 0, s => isP s
  | n + 1, s =>
    (!Nat.beq (cv (2 * s)) 1 || chk n (2 * s % 65536)) &&
    (!Nat.beq (cv (2 * s + 1)) 1 || chk n ((2 * s + 1) % 65536))

/-- `chk 28` for all windows that extend `s` by `n` digits. -/
def top : ℕ → ℕ → Bool
  | 0, s => chk 28 s
  | n + 1, s => top n (2 * s) && top n (2 * s + 1)

theorem top_run : top 16 0 = true := by decide +kernel

theorem top_spec (f : ℕ → Bool) (i n : ℕ) :
    ∀ k, top n (win f i k) = true → chk 28 (win f i (k + n)) = true := by
  induction n with
  | zero => intro k h; exact h
  | succ n ih =>
    intro k h
    rw [top, Bool.and_eq_true] at h
    have : top n (win f i (k + 1)) = true := by
      rw [win]
      cases f (i + k)
      · exact h.1
      · exact h.2
    have := ih (k + 1) this
    rwa [show k + 1 + n = k + (n + 1) by ring] at this

theorem chk_spec (f : ℕ → Bool) (n : ℕ) :
    ∀ i, chk n (win f i 16) = true → (∀ j < n, ex f (i + j) = 1) →
      isP (win f (i + n) 16) = true := by
  induction n with
  | zero => intro i h _; exact h
  | succ n ih =>
    intro i h hex
    have h0 : cv (2 * win f i 16 + (f (i + 16)).toNat) = 1 := by
      have e := hex 0 (Nat.succ_pos n)
      rw [add_zero] at e
      rw [← e]
      exact cv_win f i
    have hs := win_step f i
    rw [chk, Bool.and_eq_true] at h
    have hc : chk n (win f (i + 1) 16) = true := by
      rw [hs]
      revert h0
      cases f (i + 16)
      · intro h0
        have h1 := h.1
        simp only [Bool.toNat_false, add_zero] at h0 ⊢
        rw [h0] at h1
        simpa using h1
      · intro h0
        have h1 := h.2
        simp only [Bool.toNat_true] at h0 ⊢
        rw [h0] at h1
        simpa using h1
    have := ih (i + 1) hc (fun j hj => by
      have := hex (j + 1) (by omega)
      rwa [show i + (j + 1) = i + 1 + j by ring] at this)
    rwa [show i + 1 + n = i + (n + 1) by ring] at this

/-- 28 consecutive vertices covered exactly once force one of the five windows. -/
theorem forced (f : ℕ → Bool) (i : ℕ) (h : ∀ j < 28, ex f (i + j) = 1) :
    isP (win f (i + 28) 16) = true := by
  refine chk_spec f 28 i ?_ h
  have := top_spec f i 16 0 top_run
  simpa using this

/-! ### Finite check 2: with over-cover at most 4 the pattern cannot shift -/

/-- `(s, e) ∈ T p`: window `s` can occur `p` steps (mod 5) after the window 33825, and `e` is the
least over-cover on the way there. Only entries with `e ≤ 4` are listed. -/
def T : ℕ → List (ℕ × ℕ)
  | 0 => [
   (1248, 3), (1249, 4), (1250, 4), (1252, 4), (1256, 4), (1264, 4), (1376, 4), (17409, 4),
   (32807, 3), (32811, 3), (32813, 3), (32815, 4), (32823, 4), (32827, 4), (32829, 4), (32871, 4),
   (32875, 4), (32877, 4), (32934, 4), (32938, 4), (32940, 4), (33060, 4), (33064, 4), (33312, 4),
   (33793, 4), (33824, 4), (33825, 0), (33827, 1), (33829, 1), (33831, 2), (33833, 1), (33835, 2),
   (33837, 2), (33839, 3), (33841, 1), (33843, 2), (33845, 2), (33847, 3), (33849, 2), (33851, 3),
   (33853, 3), (33855, 4), (33889, 1), (33891, 2), (33893, 2), (33895, 3), (33897, 2), (33899, 3),
   (33901, 3), (33903, 4), (33905, 2), (33907, 3), (33909, 3), (33911, 4), (33913, 3), (33915, 4),
   (33917, 4), (33952, 1), (33953, 2), (33954, 2), (33955, 3), (33956, 2), (33957, 3), (33958, 3),
   (33959, 4), (33960, 2), (33961, 3), (33962, 3), (33963, 4), (33964, 3), (33965, 4), (33966, 4),
   (33968, 2), (33969, 3), (33970, 3), (33971, 4), (33972, 3), (33973, 4), (33974, 4), (33976, 3),
   (33977, 4), (33978, 4), (33980, 4), (34016, 2), (34017, 3), (34018, 3), (34019, 4), (34020, 3),
   (34021, 4), (34022, 4), (34024, 3), (34025, 4), (34026, 4), (34028, 4), (34032, 3), (34033, 4),
   (34034, 4), (34036, 4), (34040, 4), (34080, 2), (34081, 3), (34082, 3), (34083, 4), (34084, 3),
   (34085, 4), (34086, 4), (34088, 3), (34089, 4), (34090, 4), (34092, 4), (34096, 3), (34097, 4),
   (34098, 4), (34100, 4), (34104, 4), (34144, 3), (34145, 4), (34146, 4), (34148, 4), (34152, 4),
   (34160, 4), (34208, 4), (34336, 3), (34337, 4), (34338, 4), (34340, 4), (34344, 4), (34352, 4),
   (34400, 4), (35873, 4), (37889, 3), (37891, 4), (37893, 4), (37897, 4), (37905, 4), (37921, 4),
   (37953, 4), (38016, 4), (41985, 3), (41987, 4), (41989, 4), (41993, 4), (42001, 4), (42017, 4),
   (42049, 4), (42112, 4), (50177, 3), (50179, 4), (50181, 4), (50185, 4), (50193, 4), (50209, 4),
   (50241, 4), (50304, 4)]
  | 1 => [
   (78, 3), (79, 4), (86, 3), (87, 4), (90, 3), (91, 4), (94, 4), (110, 4),
   (118, 4), (122, 4), (1088, 4), (2050, 4), (2112, 4), (2114, 0), (2115, 1), (2118, 1),
   (2119, 2), (2122, 1), (2123, 2), (2126, 2), (2127, 3), (2130, 1), (2131, 2), (2134, 2),
   (2135, 3), (2138, 2), (2139, 3), (2142, 3), (2143, 4), (2146, 1), (2147, 2), (2150, 2),
   (2151, 3), (2154, 2), (2155, 3), (2158, 3), (2159, 4), (2162, 2), (2163, 3), (2166, 3),
   (2167, 4), (2170, 3), (2171, 4), (2174, 4), (2242, 2), (2243, 3), (2246, 3), (2247, 4),
   (2250, 3), (2251, 4), (2254, 4), (2258, 3), (2259, 4), (2262, 4), (2266, 4), (2274, 3),
   (2275, 4), (2278, 4), (2282, 4), (2290, 4), (2368, 2), (2369, 3), (2370, 3), (2371, 4),
   (2372, 3), (2373, 4), (2374, 4), (2376, 3), (2377, 4), (2378, 4), (2380, 4), (2384, 3),
   (2385, 4), (2386, 4), (2388, 4), (2392, 4), (2400, 3), (2401, 4), (2402, 4), (2404, 4),
   (2408, 4), (2416, 4), (2496, 4), (2624, 3), (2625, 4), (2626, 4), (2628, 4), (2632, 4),
   (2640, 4), (2656, 4), (3136, 3), (3137, 4), (3138, 4), (3140, 4), (3144, 4), (3152, 4),
   (3168, 4), (6210, 4), (10242, 3), (10243, 4), (10246, 4), (10250, 4), (10258, 4), (10274, 4),
   (10306, 4), (18434, 3), (18435, 4), (18438, 4), (18442, 4), (18450, 4), (18466, 4), (18498, 4),
   (34818, 3), (34819, 4), (34822, 4), (34826, 4), (34834, 4), (34850, 4), (34882, 4)]
  | 2 => [
   (156, 3), (157, 4), (158, 4), (172, 3), (173, 4), (174, 4), (180, 3), (181, 4),
   (182, 4), (188, 4), (220, 4), (236, 4), (244, 4), (2176, 4), (4100, 3), (4101, 4),
   (4102, 4), (4108, 4), (4116, 4), (4132, 4), (4164, 4), (4224, 4), (4228, 0), (4229, 1),
   (4230, 1), (4231, 2), (4236, 1), (4237, 2), (4238, 2), (4239, 3), (4244, 1), (4245, 2),
   (4246, 2), (4247, 3), (4252, 2), (4253, 3), (4254, 3), (4255, 4), (4260, 1), (4261, 2),
   (4262, 2), (4263, 3), (4268, 2), (4269, 3), (4270, 3), (4271, 4), (4276, 2), (4277, 3),
   (4278, 3), (4279, 4), (4284, 3), (4285, 4), (4286, 4), (4292, 1), (4293, 2), (4294, 2),
   (4295, 3), (4300, 2), (4301, 3), (4302, 3), (4303, 4), (4308, 2), (4309, 3), (4310, 3),
   (4311, 4), (4316, 3), (4317, 4), (4318, 4), (4324, 2), (4325, 3), (4326, 3), (4327, 4),
   (4332, 3), (4333, 4), (4334, 4), (4340, 3), (4341, 4), (4342, 4), (4348, 4), (4484, 3),
   (4485, 4), (4486, 4), (4492, 4), (4500, 4), (4516, 4), (4548, 4), (4736, 3), (4737, 4),
   (4738, 4), (4740, 4), (4744, 4), (4752, 4), (4768, 4), (4800, 4), (5248, 3), (5249, 4),
   (5250, 4), (5252, 4), (5256, 4), (5264, 4), (5280, 4), (5312, 4), (6272, 3), (6273, 4),
   (6274, 4), (6276, 4), (6280, 4), (6288, 4), (6304, 4), (6336, 4), (12420, 4), (20485, 3),
   (20487, 4), (20493, 4), (20501, 4), (20517, 4), (20549, 4), (20612, 4), (36869, 3), (36871, 4),
   (36877, 4), (36885, 4), (36901, 4), (36933, 4), (36996, 4)]
  | 3 => [
   (312, 3), (313, 4), (314, 4), (316, 4), (344, 3), (345, 4), (346, 4), (348, 4),
   (360, 3), (361, 4), (362, 4), (364, 4), (376, 4), (4352, 4), (8201, 3), (8202, 3),
   (8203, 4), (8205, 4), (8206, 4), (8217, 4), (8218, 4), (8233, 4), (8234, 4), (8265, 4),
   (8266, 4), (8328, 4), (8448, 4), (8456, 0), (8457, 1), (8458, 1), (8459, 2), (8460, 1),
   (8461, 2), (8462, 2), (8463, 3), (8472, 1), (8473, 2), (8474, 2), (8475, 3), (8476, 2),
   (8477, 3), (8478, 3), (8479, 4), (8488, 1), (8489, 2), (8490, 2), (8491, 3), (8492, 2),
   (8493, 3), (8494, 3), (8495, 4), (8504, 2), (8505, 3), (8506, 3), (8507, 4), (8508, 3),
   (8509, 4), (8510, 4), (8520, 1), (8521, 2), (8522, 2), (8523, 3), (8524, 2), (8525, 3),
   (8526, 3), (8527, 4), (8536, 2), (8537, 3), (8538, 3), (8539, 4), (8540, 3), (8541, 4),
   (8542, 4), (8552, 2), (8553, 3), (8554, 3), (8555, 4), (8556, 3), (8557, 4), (8558, 4),
   (8568, 3), (8569, 4), (8570, 4), (8572, 4), (8584, 2), (8585, 3), (8586, 3), (8587, 4),
   (8588, 3), (8589, 4), (8590, 4), (8600, 3), (8601, 4), (8602, 4), (8604, 4), (8616, 3),
   (8617, 4), (8618, 4), (8620, 4), (8632, 4), (8648, 3), (8649, 4), (8650, 4), (8652, 4),
   (8664, 4), (8680, 4), (8968, 4), (9472, 3), (9473, 4), (9474, 4), (9476, 4), (9480, 4),
   (9488, 4), (9504, 4), (9536, 4), (10496, 3), (10497, 4), (10498, 4), (10500, 4), (10504, 4),
   (10512, 4), (10528, 4), (10560, 4), (12544, 3), (12545, 4), (12546, 4), (12548, 4), (12552, 4),
   (12560, 4), (12576, 4), (12608, 4), (24840, 4), (40971, 3), (40975, 4), (40987, 4), (41003, 4),
   (41035, 4), (41098, 4), (41224, 4)]
  | _ => [
   (624, 3), (625, 4), (626, 4), (628, 4), (632, 4), (688, 4), (720, 4), (8704, 4),
   (16403, 3), (16405, 3), (16406, 3), (16407, 4), (16411, 4), (16413, 4), (16414, 4), (16435, 4),
   (16437, 4), (16438, 4), (16467, 4), (16469, 4), (16470, 4), (16530, 4), (16532, 4), (16656, 4),
   (16896, 4), (16912, 0), (16913, 1), (16914, 1), (16915, 2), (16916, 1), (16917, 2), (16918, 2),
   (16919, 3), (16920, 1), (16921, 2), (16922, 2), (16923, 3), (16924, 2), (16925, 3), (16926, 3),
   (16927, 4), (16944, 1), (16945, 2), (16946, 2), (16947, 3), (16948, 2), (16949, 3), (16950, 3),
   (16951, 4), (16952, 2), (16953, 3), (16954, 3), (16955, 4), (16956, 3), (16957, 4), (16958, 4),
   (16976, 1), (16977, 2), (16978, 2), (16979, 3), (16980, 2), (16981, 3), (16982, 3), (16983, 4),
   (16984, 2), (16985, 3), (16986, 3), (16987, 4), (16988, 3), (16989, 4), (16990, 4), (17008, 2),
   (17009, 3), (17010, 3), (17011, 4), (17012, 3), (17013, 4), (17014, 4), (17016, 3), (17017, 4),
   (17018, 4), (17020, 4), (17040, 2), (17041, 3), (17042, 3), (17043, 4), (17044, 3), (17045, 4),
   (17046, 4), (17048, 3), (17049, 4), (17050, 4), (17052, 4), (17072, 3), (17073, 4), (17074, 4),
   (17076, 4), (17080, 4), (17104, 3), (17105, 4), (17106, 4), (17108, 4), (17112, 4), (17136, 4),
   (17168, 3), (17169, 4), (17170, 4), (17172, 4), (17176, 4), (17200, 4), (17232, 4), (17936, 4),
   (18944, 3), (18945, 4), (18946, 4), (18948, 4), (18952, 4), (18960, 4), (18976, 4), (19008, 4),
   (20992, 3), (20993, 4), (20994, 4), (20996, 4), (21000, 4), (21008, 4), (21024, 4), (21056, 4),
   (25088, 3), (25089, 4), (25090, 4), (25092, 4), (25096, 4), (25104, 4), (25120, 4), (25152, 4),
   (49680, 4)]

/-- Window `s` is listed at phase `p` with over-cover at most `e`. -/
def has (p s e : ℕ) : Bool := (T p).any fun x => Nat.beq x.1 s && Nat.ble x.2 e

/-- One step from the entry `(s, e)` of phase `p`, `w` being the 17-digit window. -/
def okStep (p e w : ℕ) : Bool :=
  Nat.beq (cv w) 0 || Nat.ble 6 (e + cv w) || has ((p + 1) % 5) (w % 65536) (e + cv w - 1)

/-- The table is closed under steps that keep the total over-cover at most 4. -/
def closed (p : ℕ) : Bool :=
  (T p).all fun x => okStep p x.2 (2 * x.1) && okStep p x.2 (2 * x.1 + 1)

theorem closed_run : ∀ p < 5, closed p = true := by decide +kernel

/-- Each of the five windows is listed with over-cover 0 at some phase, and is not listed at the
next phase. -/
theorem noReturn : ∀ s ∈ [33825, 16912, 8456, 4228, 2114],
    ∃ p < 5, has p s 0 = true ∧ has ((p + 1) % 5) s 4 = false := by decide +kernel

theorem has_mono {p s e e' : ℕ} (h : has p s e = true) (hee : e ≤ e') : has p s e' = true := by
  simp only [has, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h ⊢
  obtain ⟨x, hx, h1, h2⟩ := h
  exact ⟨x, hx, h1, h2.trans hee⟩

theorem has_step (f : ℕ → Bool) {p i e : ℕ} (hp : p < 5) (h : has p (win f i 16) e = true)
    (h1 : 1 ≤ ex f i) (h4 : e + ex f i ≤ 5) :
    has ((p + 1) % 5) (win f (i + 1) 16) (e + ex f i - 1) = true := by
  simp only [has, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  obtain ⟨⟨s, e0⟩, hx, hs, he⟩ := h
  simp only at hs he
  have hc := List.all_eq_true.mp (closed_run p hp) _ hx
  rw [Bool.and_eq_true] at hc
  have hcv : cv (2 * win f i 16 + (f (i + 16)).toNat) = ex f i := cv_win f i
  have hk : okStep p e0 (2 * win f i 16 + (f (i + 16)).toNat) = true := by
    rw [← hs]
    cases f (i + 16)
    · exact hc.1
    · exact hc.2
  rw [okStep, hcv, ← win_step] at hk
  simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hk
  rcases hk with (hk | hk) | hk
  · omega
  · omega
  · exact has_mono hk (by omega)

theorem has_walk (f : ℕ → Bool) {p i : ℕ} (hp : p < 5) (h : has p (win f i 16) 0 = true)
    (h1 : ∀ j, 1 ≤ ex f j) (n : ℕ) (hn : ∑ j ∈ range n, ex f (i + j) ≤ n + 4) :
    has ((p + n) % 5) (win f (i + n) 16) (∑ j ∈ range n, ex f (i + j) - n) = true := by
  induction n with
  | zero => simpa [Nat.mod_eq_of_lt hp] using h
  | succ n ih =>
    rw [sum_range_succ] at hn ⊢
    have hge : n ≤ ∑ j ∈ range n, ex f (i + j) := by
      have := sum_le_sum (s := range n) (f := fun _ => 1) (g := fun j => ex f (i + j))
        (fun j _ => h1 (i + j))
      simpa using this
    have h1n := h1 (i + n)
    have := has_step f (Nat.mod_lt _ (by norm_num)) (ih (by omega)) h1n (by omega)
    have e1 : ((p + n) % 5 + 1) % 5 = (p + (n + 1)) % 5 := by omega
    rw [e1, show i + n + 1 = i + (n + 1) by ring] at this
    exact has_mono this (by omega)

/-! ### A cyclic sequence with total cover at most 245 -/

theorem win_congr {f : ℕ → Bool} {i i' : ℕ} (h : ∀ j, f (i + j) = f (i' + j)) (k : ℕ) :
    win f i k = win f i' k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [win, win, ih, h k]

theorem no_sequence (f : ℕ → Bool) (hper : ∀ i, f (i + 241) = f i) (h1 : ∀ j, 1 ≤ ex f j)
    (hsum : ∀ s, ∑ j ∈ range 241, ex f (s + j) ≤ 245) : False := by
  -- a run of 28 vertices covered exactly once
  have block : ∀ s, (∀ j < 28, ex f (s + j) = 1) ∨ 29 ≤ ∑ j ∈ range 28, ex f (s + j) := by
    intro s
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨j, hj, hne⟩, hlt⟩ := hcon
    have : ∑ j ∈ range 28, 1 < ∑ j ∈ range 28, ex f (s + j) :=
      sum_lt_sum (fun j _ => h1 (s + j)) ⟨j, mem_range.mpr hj, by have := h1 (s + j); omega⟩
    simp only [sum_const, card_range, smul_eq_mul, mul_one] at this
    omega
  have run : ∃ s, ∀ j < 28, ex f (s + j) = 1 := by
    by_contra hcon
    push Not at hcon
    have hb : ∀ s, 29 ≤ ∑ j ∈ range 28, ex f (s + j) := fun s =>
      (block s).resolve_left fun h => by
        obtain ⟨j, hj, hne⟩ := hcon s
        exact hne (h j hj)
    have h := hsum 0
    have hlast : 101 ≤ ∑ j ∈ range 101, ex f (140 + j) := by
      have := sum_le_sum (s := range 101) (f := fun _ => 1) (g := fun j => ex f (140 + j))
        (fun j _ => h1 (140 + j))
      simpa using this
    have a0 := hb 0
    have a1 := hb 28
    have a2 := hb 56
    have a3 := hb 84
    have a4 := hb 112
    simp only [zero_add] at h a0
    rw [show 241 = 28 + 28 + 28 + 28 + 28 + 101 by norm_num, sum_range_add, sum_range_add,
      sum_range_add, sum_range_add, sum_range_add] at h
    norm_num at h
    omega
  obtain ⟨s, hs⟩ := run
  -- go once round the circle from the forced window
  have hP := forced f s hs
  have hmem : win f (s + 28) 16 ∈ [33825, 16912, 8456, 4228, 2114] := by
    simp only [isP, Bool.or_eq_true, Nat.beq_eq] at hP
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    tauto
  obtain ⟨p, hp, h0, hno⟩ := noReturn _ hmem
  have hw := has_walk f hp h0 h1 241 (hsum (s + 28))
  have hback : win f (s + 28 + 241) 16 = win f (s + 28) 16 :=
    win_congr (fun j => by rw [show s + 28 + 241 + j = s + 28 + j + 241 by ring, hper]) 16
  rw [hback, show (p + 241) % 5 = (p + 1) % 5 by omega] at hw
  have := has_mono hw (e' := 4) (by have := hsum (s + 28); omega)
  rw [hno] at this
  exact Bool.false_ne_true this

/-! ### Lower bound -/

/-- Sum over `241` consecutive integers equals the sum over `ℤ/241ℤ`. -/
theorem sum_period (g : ZMod 241 → ℕ) (s : ℕ) :
    ∑ j ∈ range 241, g ((s + j : ℕ) : ZMod 241) = ∑ v, g v := by
  have e : ∑ v, g v = ∑ v : ZMod 241, g (s + v) :=
    (Equiv.sum_comp (Equiv.addLeft (s : ZMod 241)) g).symm
  have h := Fin.sum_univ_eq_sum_range (fun j : ℕ => g ((s : ZMod 241) + (j : ZMod 241))) 241
  rw [e]
  push_cast
  rw [← h]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv : ((ZMod.val (n := 241) v : ℕ) : ZMod 241) = v := ZMod.natCast_zmod_val (n := 241) v
  exact congrArg (fun z => g ((s : ZMod 241) + z)) hv

theorem card_ge {D : Finset (ZMod 241)} (hD : IsDominating G D) : 50 ≤ D.card := by
  by_contra hlt
  push Not at hlt
  let f : ℕ → Bool := fun i => decide ((i : ZMod 241) ∈ D)
  have hf : ∀ i : ℕ, (f i).toNat = if (i : ZMod 241) ∈ D then 1 else 0 := by
    intro i
    by_cases h : (i : ZMod 241) ∈ D <;> simp [f, h]
  have hone : ∀ i : ℕ, (i : ZMod 241) ∈ D → 1 ≤ (f i).toNat := fun i h => by simp [f, h]
  refine no_sequence f ?_ ?_ ?_
  · intro i
    have : ((241 : ℕ) : ZMod 241) = 0 := ZMod.natCast_self 241
    simp only [f, Nat.cast_add, this, add_zero]
  · intro i
    have h := hD ((i + 8 : ℕ) : ZMod 241)
    unfold ex
    rcases h with h | ⟨u, hu, h | h | h | h⟩
    · have := hone _ h; omega
    · have : ((i + 9 : ℕ) : ZMod 241) ∈ D := by convert hu using 1; rw [h]; push_cast; ring
      have := hone _ this; omega
    · have : ((i + 7 : ℕ) : ZMod 241) ∈ D := by convert hu using 1; rw [h]; push_cast; ring
      have := hone _ this; omega
    · have : ((i + 16 : ℕ) : ZMod 241) ∈ D := by convert hu using 1; rw [h]; push_cast; ring
      have := hone _ this; omega
    · have : ((i : ℕ) : ZMod 241) ∈ D := by convert hu using 1; rw [h]; push_cast; ring
      have := hone _ this; omega
  · intro s
    have hc : ∀ c, ∑ j ∈ range 241, (f (s + j + c)).toNat = D.card := by
      intro c
      have := sum_period (fun v => if v ∈ D then 1 else 0) (s + c)
      rw [show (∑ v : ZMod 241, if v ∈ D then 1 else 0) = D.card by simp] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf, show s + j + c = s + c + j by ring]
    have h0 := hc 0
    simp only [add_zero] at h0
    simp only [ex, sum_add_distrib, hc, h0]
    omega

/-! ### Upper bound -/

/-- A dominating set with 50 vertices, as a list of representatives. -/
def L50 : List ℕ :=
  [1, 6, 11, 16, 21, 26, 31, 36, 41, 42, 46, 47, 52, 57, 62, 67, 72, 77, 82, 87, 92, 97, 102, 107,
   112, 117, 122, 127, 132, 137, 142, 147, 152, 157, 162, 167, 172, 177, 182, 187, 192, 197, 202,
   207, 212, 217, 222, 227, 232, 237]

/-- The same set in `ℤ/241ℤ`. -/
def D50 : Finset (ZMod 241) := (L50.map fun i => (i : ZMod 241)).toFinset

theorem D50_card : D50.card = 50 := by decide +kernel

theorem D50_dominating : IsDominating G D50 := by
  have key : ∀ v : ZMod 241, v ∈ D50 ∨ v + 1 ∈ D50 ∨ v - 1 ∈ D50 ∨ v + 8 ∈ D50 ∨ v - 8 ∈ D50 := by
    decide +kernel
  intro v
  rcases key v with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr ⟨_, h, Or.inl rfl⟩
  · exact Or.inr ⟨_, h, Or.inr (Or.inl rfl)⟩
  · exact Or.inr ⟨_, h, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact Or.inr ⟨_, h, Or.inr (Or.inr (Or.inr rfl))⟩

/-! ### The answer -/

/-- 50 is the least size of a dominating set of `G`. -/
theorem isLeast_card : IsLeast {k | ∃ D : Finset (ZMod 241), IsDominating G D ∧ D.card = k} 50 :=
  ⟨⟨D50, D50_dominating, D50_card⟩, by rintro k ⟨D, hD, rfl⟩; exact card_ge hD⟩

/-- **The domination number of `C_241(1, 8)` is 50.** -/
theorem dominationNumber_eq : dominationNumber G = 50 := isLeast_card.csInf_eq

/-- The same result for Mathlib's `circulantGraph`. -/
theorem dominationNumber_circulantGraph :
    dominationNumber (SimpleGraph.circulantGraph ({1, 8} : Set (ZMod 241))) = 50 := by
  rw [← G_eq_circulantGraph, dominationNumber_eq]

end Circulant241
