module

public import Circulant101.Spectrum
public import Circulant101.Search

@[expose] public section

/-!
# Rational bounds for `2 cos (2 pi k / 101)`

Starting from the Taylor bound at `t = 2 pi / (101 * 2^12)` (with Mathlib's 20 digits of `pi`), the
angle is doubled twelve times, and then `2 cos (k x)` for `k ≤ 50` follows from
`2 cos (2 k x) = (2 cos (k x))^2 - 2` and
`2 cos ((2k+1) x) = 2 cos (k x) * 2 cos ((k+1) x) - 2 cos x`. All errors are tracked.
-/

open Finset

namespace Circulant101

/-- The scale `2^80`, kept opaque for the elaborator. -/
noncomputable def Kr : ℝ := 2 ^ 80

theorem Kr_eq : Kr = 2 ^ 80 := rfl

theorem Kr_pos : 0 < Kr := by rw [Kr_eq]; positivity

attribute [irreducible] Kr

/-- `|2 cos x - a / 2^80| ≤ E / 2^80`. -/
def Near (x : ℝ) (a E : ℤ) : Prop := |2 * Real.cos x * Kr - (a : ℝ)| ≤ (E : ℝ)

/-- Error propagation for `V = X Y / K - W`, in abstract form. -/
theorem abs_error {K X Y W V a b c' d E F G H : ℝ} (hK : 0 < K) (hX : |X| ≤ 2 * K)
    (hY : |Y| ≤ 2 * K) (hx : |X - a| ≤ E) (hy : |Y - b| ≤ F) (hw : |W - c'| ≤ G)
    (hV : K * V = X * Y - K * W)
    (h1 : 2 * K * E + (2 * K + E) * F + K * G + (a * b - K * c' - K * d) ≤ K * H)
    (h2 : 2 * K * E + (2 * K + E) * F + K * G - (a * b - K * c' - K * d) ≤ K * H) :
    |V - d| ≤ H := by
  have hE : 0 ≤ E := (abs_nonneg _).trans hx
  have ha : |a| ≤ 2 * K + E := by
    calc |a| = |X - (X - a)| := by congr 1; ring
      _ ≤ |X| + |X - a| := abs_sub _ _
      _ ≤ _ := add_le_add hX hx
  have h3 : |X * Y - a * b| ≤ 2 * K * E + (2 * K + E) * F := by
    calc |X * Y - a * b| = |(X - a) * Y + a * (Y - b)| := by congr 1; ring
      _ ≤ |(X - a) * Y| + |a * (Y - b)| := abs_add_le _ _
      _ = |X - a| * |Y| + |a| * |Y - b| := by rw [abs_mul (X - a), abs_mul a]
      _ ≤ E * (2 * K) + (2 * K + E) * F :=
        add_le_add (mul_le_mul hx hY (abs_nonneg _) hE)
          (mul_le_mul ha hy (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have h4 : |K * W - K * c'| ≤ K * G := by
    rw [← mul_sub, abs_mul, abs_of_pos hK]
    exact mul_le_mul_of_nonneg_left hw hK.le
  have h5 : |K * (V - d)| ≤ K * H := by
    rw [abs_le] at h3 h4 ⊢
    constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
  rw [abs_mul, abs_of_pos hK] at h5
  exact le_of_mul_le_mul_left h5 hK

theorem abs_two_cos_le (x K : ℝ) (hK : 0 < K) : |2 * Real.cos x * K| ≤ 2 * K := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hK]
  have := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one x) hK.le
  linarith

theorem Near.mul {x y w v : ℝ} {a b c' d E F G H : ℤ} (hx : Near x a E) (hy : Near y b F)
    (hw : Near w c' G) (hv : 2 * Real.cos v = 2 * Real.cos x * (2 * Real.cos y) - 2 * Real.cos w)
    (h1 : 2 * 2 ^ 80 * E + (2 * 2 ^ 80 + E) * F + 2 ^ 80 * G + (a * b - 2 ^ 80 * c' - 2 ^ 80 * d)
      ≤ 2 ^ 80 * H)
    (h2 : 2 * 2 ^ 80 * E + (2 * 2 ^ 80 + E) * F + 2 ^ 80 * G - (a * b - 2 ^ 80 * c' - 2 ^ 80 * d)
      ≤ 2 ^ 80 * H) : Near v d H := by
  have h1' : 2 * (2 : ℝ) ^ 80 * E + (2 * 2 ^ 80 + E) * F + 2 ^ 80 * G +
      (a * b - 2 ^ 80 * c' - 2 ^ 80 * d) ≤ 2 ^ 80 * H := by exact_mod_cast h1
  have h2' : 2 * (2 : ℝ) ^ 80 * E + (2 * 2 ^ 80 + E) * F + 2 ^ 80 * G -
      (a * b - 2 ^ 80 * c' - 2 ^ 80 * d) ≤ 2 ^ 80 * H := by exact_mod_cast h2
  rw [← Kr_eq] at h1' h2'
  refine abs_error Kr_pos (abs_two_cos_le x _ Kr_pos) (abs_two_cos_le y _ Kr_pos) hx hy hw ?_ h1' h2'
  rw [hv]; ring

theorem near_zero : Near 0 (2 ^ 81) 0 := by
  unfold Near; rw [Real.cos_zero, Kr_eq]; norm_num

theorem Near.dbl {x v : ℝ} {a d E H : ℤ} (hx : Near x a E) (hv : v = 2 * x)
    (h1 : 2 * 2 ^ 80 * E + (2 * 2 ^ 80 + E) * E + 2 ^ 80 * 0 + (a * a - 2 ^ 80 * 2 ^ 81 - 2 ^ 80 * d)
      ≤ 2 ^ 80 * H)
    (h2 : 2 * 2 ^ 80 * E + (2 * 2 ^ 80 + E) * E + 2 ^ 80 * 0 - (a * a - 2 ^ 80 * 2 ^ 81 - 2 ^ 80 * d)
      ≤ 2 ^ 80 * H) : Near v d H := by
  refine hx.mul hx near_zero ?_ h1 h2
  rw [hv, Real.cos_two_mul, Real.cos_zero]; ring

theorem Near.odd {k : ℕ} {t : ℝ} {a b c' d E F G H : ℤ} (hx : Near ((k : ℕ) * t) a E)
    (hy : Near ((k + 1 : ℕ) * t) b F) (hw : Near ((1 : ℕ) * t) c' G)
    (h1 : 2 * 2 ^ 80 * E + (2 * 2 ^ 80 + E) * F + 2 ^ 80 * G + (a * b - 2 ^ 80 * c' - 2 ^ 80 * d)
      ≤ 2 ^ 80 * H)
    (h2 : 2 * 2 ^ 80 * E + (2 * 2 ^ 80 + E) * F + 2 ^ 80 * G - (a * b - 2 ^ 80 * c' - 2 ^ 80 * d)
      ≤ 2 ^ 80 * H) : Near ((2 * k + 1 : ℕ) * t) d H := by
  refine hx.mul hy hw ?_ h1 h2
  have e1 : ((2 * k + 1 : ℕ) : ℝ) * t = (k : ℕ) * t + (k + 1 : ℕ) * t := by push_cast; ring
  have e2 : ((1 : ℕ) : ℝ) * t = (k + 1 : ℕ) * t - (k : ℕ) * t := by push_cast; ring
  rw [e1, e2, Real.cos_add, Real.cos_sub]; ring

theorem Near.even {k : ℕ} {t : ℝ} {a d E H : ℤ} (hx : Near ((k : ℕ) * t) a E)
    (h1 : 2 * 2 ^ 80 * E + (2 * 2 ^ 80 + E) * E + 2 ^ 80 * 0 + (a * a - 2 ^ 80 * 2 ^ 81 - 2 ^ 80 * d)
      ≤ 2 ^ 80 * H)
    (h2 : 2 * 2 ^ 80 * E + (2 * 2 ^ 80 + E) * E + 2 ^ 80 * 0 - (a * a - 2 ^ 80 * 2 ^ 81 - 2 ^ 80 * d)
      ≤ 2 ^ 80 * H) : Near ((2 * k : ℕ) * t) d H :=
  hx.dbl (by push_cast; ring) h1 h2

/-- The base angle `2 pi / 101`. -/
noncomputable def th : ℝ := 2 * Real.pi / 101

theorem near_start : Near (th / 2 ^ 12) 2417851638950391592335605 12061 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  set x := th / 2 ^ 12 with hx
  have hxl : 2 * 3.14159265358979323846 / 101 / 2 ^ 12 ≤ x := by rw [hx, th]; gcongr
  have hxu : x ≤ 2 * 3.14159265358979323847 / 101 / 2 ^ 12 := by rw [hx, th]; gcongr
  have hx0 : 0 ≤ x := le_trans (by norm_num) hxl
  have h3 := Real.cos_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hxu.trans (by norm_num))
  rw [abs_of_nonneg hx0] at h3
  have h4 : x ^ 2 ≤ (2 * 3.14159265358979323847 / 101 / 2 ^ 12) ^ 2 := by gcongr
  have h5 : (2 * 3.14159265358979323846 / 101 / 2 ^ 12) ^ 2 ≤ x ^ 2 := by gcongr
  have h6 : x ^ 4 ≤ (2 * 3.14159265358979323847 / 101 / 2 ^ 12) ^ 4 := by gcongr
  unfold Near
  rw [Kr_eq]
  rw [abs_le] at h3 ⊢
  norm_num at h3 h4 h5 h6 ⊢
  constructor <;> linarith [h3.1, h3.2]

theorem near_half_11 : Near (th / 2 ^ 11) (2417851638113791321169693) 48246 :=
  near_start.dbl (by ring) (by norm_num) (by norm_num)

theorem near_half_10 : Near (th / 2 ^ 10) (2417851634767390237470948) 192986 :=
  near_half_11.dbl (by ring) (by norm_num) (by norm_num)

theorem near_half_9 : Near (th / 2 ^ 9) (2417851621381785918114468) 771945 :=
  near_half_10.dbl (by ring) (by norm_num) (by norm_num)

theorem near_half_8 : Near (th / 2 ^ 8) (2417851567839368887704536) 3087781 :=
  near_half_9.dbl (by ring) (by norm_num) (by norm_num)

theorem near_half_7 : Near (th / 2 ^ 7) (2417851353669704718320577) 12351125 :=
  near_half_8.dbl (by ring) (by norm_num) (by norm_num)

theorem near_half_6 : Near (th / 2 ^ 6) (2417850496991111276875087) 49404502 :=
  near_half_7.dbl (by ring) (by norm_num) (by norm_num)

theorem near_half_5 : Near (th / 2 ^ 5) (2417847070277749288413221) 197618010 :=
  near_half_6.dbl (by ring) (by norm_num) (by norm_num)

theorem near_half_4 : Near (th / 2 ^ 4) (2417833363440489763657095) 790472042 :=
  near_half_5.dbl (by ring) (by norm_num) (by norm_num)

theorem near_half_3 : Near (th / 2 ^ 3) (2417778536350466016167933) 3161888170 :=
  near_half_4.dbl (by ring) (by norm_num) (by norm_num)

theorem near_half_2 : Near (th / 2 ^ 2) (2417559232134567759646635) 12647552682 :=
  near_half_3.dbl (by ring) (by norm_num) (by norm_num)

theorem near_half_1 : Near (th / 2 ^ 1) (2416682081576017472426095) 50590210729 :=
  near_half_2.dbl (by ring) (by norm_num) (by norm_num)

theorem near_half_0 : Near (th / 2 ^ 0) (2413174540087789668456425) 202360842917 :=
  near_half_1.dbl (by ring) (by norm_num) (by norm_num)

theorem near_1 : Near ((1 : ℕ) * th) 2413174540087789668456425 202360842917 := by
  have := near_half_0
  rwa [show th / 2 ^ 0 = (1 : ℕ) * th by push_cast; ring] at this

theorem near_2 : Near ((2 : ℕ) * th) (2399161337451355066446650) 809443371670 :=
  Near.even (k := 1) near_1 (by norm_num) (by norm_num)

theorem near_3 : Near ((3 : ℕ) * th) (2375866245678649428041644) 2225969272092 :=
  Near.odd (k := 1) near_1 near_2 near_1 (by norm_num) (by norm_num)

theorem near_4 : Near ((4 : ℕ) * th) (2343379388954269362242534) 3237773486681 :=
  Near.even (k := 2) near_2 (by norm_num) (by norm_num)

theorem near_5 : Near ((5 : ℕ) * th) (2301826452615751170087894) 6273186130443 :=
  Near.odd (k := 2) near_2 near_3 near_1 (by norm_num) (by norm_num)

theorem near_6 : Near ((6 : ℕ) * th) (2251368196901416453888592) 8903877088374 :=
  Near.even (k := 3) near_3 (by norm_num) (by norm_num)

theorem near_7 : Near ((7 : ℕ) * th) (2192199835000240490501392) 11129846360469 :=
  Near.odd (k := 3) near_3 near_4 near_1 (by norm_num) (by norm_num)

theorem near_8 : Near ((8 : ℕ) * th) (2124550277809947603401523) 12951093946734 :=
  Near.even (k := 4) near_4 (by norm_num) (by norm_num)

theorem near_9 : Near ((9 : ℕ) * th) (2048681248325217743838091) 19224280077183 :=
  Near.odd (k := 4) near_4 near_5 near_1 (by norm_num) (by norm_num)

theorem near_10 : Near ((10 : ℕ) * th) (1964886269082264264496431) 25092744521806 :=
  Near.even (k := 5) near_5 (by norm_num) (by norm_num)

theorem near_11 : Near ((11 : ℕ) * th) (1873489526577163107965847) 30556487280598 :=
  Near.odd (k := 5) near_5 near_6 near_1 (by norm_num) (by norm_num)

theorem near_12 : Near ((12 : ℕ) * th) (1774844617051278288123822) 35615508353563 :=
  Near.even (k := 6) near_6 (by norm_num) (by norm_num)

theorem near_13 : Near ((13 : ℕ) * th) (1669333178496096200509816) 40269807740686 :=
  Near.odd (k := 6) near_6 near_7 near_1 (by norm_num) (by norm_num)

theorem near_14 : Near ((14 : ℕ) * th) (1557363414169976301166817) 44519385441980 :=
  Near.even (k := 7) near_7 (by norm_num) (by norm_num)

theorem near_15 : Near ((15 : ℕ) * th) (1439368513339045013324211) 48364241457443 :=
  Near.odd (k := 7) near_7 near_8 near_1 (by norm_num) (by norm_num)

theorem near_16 : Near ((16 : ℕ) * th) (1315804975352079545170257) 51804375787075 :=
  Near.even (k := 8) near_8 (by norm_num) (by norm_num)

theorem near_17 : Near ((17 : ℕ) * th) (1187150843533210315962397) 64553108890959 :=
  Near.odd (k := 8) near_8 near_9 near_1 (by norm_num) (by norm_num)

theorem near_18 : Near ((18 : ℕ) * th) (1053903855725168028089166) 76897120309039 :=
  Near.even (k := 9) near_9 (by norm_num) (by norm_num)

theorem near_19 : Near ((19 : ℕ) * th) (916579518638264273397881) 88836410041295 :=
  Near.odd (k := 9) near_9 near_10 near_1 (by norm_num) (by norm_num)

theorem near_20 : Near ((20 : ℕ) * th) (775709113455075377012267) 100370978087746 :=
  Near.even (k := 10) near_10 (by norm_num) (by norm_num)

theorem near_21 : Near ((21 : ℕ) * th) (631837640406757511277088) 111500824448360 :=
  Near.odd (k := 10) near_10 near_11 near_1 (by norm_num) (by norm_num)

theorem near_22 : Near ((22 : ℕ) * th) (485521710273028015273076) 122225949123165 :=
  Near.even (k := 11) near_11 (by norm_num) (by norm_num)

theorem near_23 : Near ((23 : ℕ) * th) (337327390963189879805960) 132546352112140 :=
  Near.odd (k := 11) near_11 near_12 near_1 (by norm_num) (by norm_num)

theorem near_24 : Near ((24 : ℕ) * th) (187828017509359075486722) 142462033415303 :=
  Near.even (k := 12) near_12 (by norm_num) (by norm_num)

theorem near_25 : Near ((25 : ℕ) * th) (37601973944605480911768) 151972993032604 :=
  Near.odd (k := 12) near_12 near_13 near_1 (by norm_num) (by norm_num)

theorem near_26 : Near ((26 : ℕ) * th) (-112769544352510024605843) 161079230964087 :=
  Near.even (k := 13) near_13 (by norm_num) (by norm_num)

theorem near_27 : Near ((27 : ℕ) * th) (-262704779189948020801963) 169780747209732 :=
  Near.odd (k := 13) near_13 near_14 near_1 (by norm_num) (by norm_num)

theorem near_28 : Near ((28 : ℕ) * th) (-411623660271619018509609) 178077541769561 :=
  Near.even (k := 14) near_14 (by norm_num) (by norm_num)

theorem near_29 : Near ((29 : ℕ) * th) (-558950049376670404224824) 185969614643545 :=
  Near.odd (k := 14) near_14 near_15 near_1 (by norm_num) (by norm_num)

theorem near_30 : Near ((30 : ℕ) * th) (-704113969326338166402591) 193456965831708 :=
  Near.even (k := 15) near_15 (by norm_num) (by norm_num)

theorem near_31 : Near ((31 : ℕ) * th) (-846553809114923669277777) 200539595334027 :=
  Near.odd (k := 15) near_15 near_16 near_1 (by norm_num) (by norm_num)

theorem near_32 : Near ((32 : ℕ) * th) (-985718496673672109668736) 207217503150521 :=
  Near.even (k := 16) near_16 (by norm_num) (by norm_num)

theorem near_33 : Near ((33 : ℕ) * th) (-1121069630861551307744582) 232917330201752 :=
  Near.odd (k := 16) near_16 near_17 near_1 (by norm_num) (by norm_num)

theorem near_34 : Near ((34 : ℕ) * th) (-1252083564434672684469563) 258212435567284 :=
  Near.even (k := 17) near_17 (by norm_num) (by norm_num)

theorem near_35 : Near ((35 : ℕ) * th) (-1378253429935750388576376) 283102819247020 :=
  Near.odd (k := 17) near_17 near_18 near_1 (by norm_num) (by norm_num)

theorem near_36 : Near ((36 : ℕ) * th) (-1499091100665825819555973) 307588481241048 :=
  Near.even (k := 18) near_18 (by norm_num) (by norm_num)

theorem near_37 : Near ((37 : ℕ) * th) (-1614129079151638896948479) 331669421549236 :=
  Near.odd (k := 18) near_18 near_19 near_1 (by norm_num) (by norm_num)

theorem near_38 : Near ((38 : ℕ) * th) (-1722922305802532683741463) 355345640171709 :=
  Near.even (k := 19) near_19 (by norm_num) (by norm_num)

theorem near_39 : Near ((39 : ℕ) * th) (-1825049880759549162579841) 378617137108376 :=
  Near.odd (k := 19) near_19 near_20 near_1 (by norm_num) (by norm_num)

theorem near_40 : Near ((40 : ℕ) * th) (-1920116692275216512012434) 401483912359318 :=
  Near.even (k := 20) near_20 (by norm_num) (by norm_num)

theorem near_41 : Near ((41 : ℕ) * th) (-2007754945324142826566789) 423945965924387 :=
  Near.odd (k := 20) near_20 near_21 near_1 (by norm_num) (by norm_num)

theorem near_42 : Near ((42 : ℕ) * th) (-2087625584530518852431961) 446003297803725 :=
  Near.even (k := 21) near_21 (by norm_num) (by norm_num)

theorem near_43 : Near ((43 : ℕ) * th) (-2159419605907499658790558) 467655907997242 :=
  Near.odd (k := 21) near_21 near_22 near_1 (by norm_num) (by norm_num)

theorem near_44 : Near ((44 : ℕ) * th) (-2222859252333600405035652) 488903796505018 :=
  Near.even (k := 22) near_22 (by norm_num) (by norm_num)

theorem near_45 : Near ((45 : ℕ) * th) (-2277699088141040270487754) 509746963326929 :=
  Near.odd (k := 22) near_22 near_23 near_1 (by norm_num) (by norm_num)

theorem near_46 : Near ((46 : ℕ) * th) (-2323726948658661001204363) 530185408463093 :=
  Near.even (k := 23) near_23 (by norm_num) (by norm_num)

theorem near_47 : Near ((47 : ℕ) * th) (-2360764761035822987057806) 550219131913424 :=
  Near.odd (k := 23) near_23 near_24 near_1 (by norm_num) (by norm_num)

theorem near_48 : Near ((48 : ℕ) * th) (-2388669233171670674309865) 569848133678001 :=
  Near.even (k := 24) near_24 (by norm_num) (by norm_num)

theorem near_49 : Near ((49 : ℕ) * th) (-2407332408084433822153549) 589072413756641 :=
  Near.odd (k := 24) near_24 near_25 near_1 (by norm_num) (by norm_num)

theorem near_50 : Near ((50 : ℕ) * th) (-2416682081576017472426095) 607891972149521 :=
  Near.even (k := 25) near_25 (by norm_num) (by norm_num)

theorem c_le_of_near {m : ℕ} (hm : m < 101) {a E : ℤ} {u : ℕ} (h : Near ((m : ℕ) * th) a E)
    (hu : 2 ^ 81 - a + E ≤ 2 ^ 60 * u) : 2 ^ 20 * c (m : ZMod 101) ≤ u := by
  have hu' : (2 : ℝ) ^ 81 - a + E ≤ 2 ^ 60 * u := by exact_mod_cast hu
  unfold Near at h
  rw [c, ZMod.val_natCast_of_lt hm, show 2 * Real.pi * (m : ℝ) / 101 = (m : ℕ) * th by rw [th]; ring]
  have h1 := (abs_le.1 h).1
  rw [Kr_eq] at h1
  generalize Real.cos ((m : ℕ) * th) = y at h1 ⊢
  norm_num at h1 hu' ⊢
  linarith

theorem c_le_half (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 50) :
    2 ^ 20 * c (m : ZMod 101) ≤ (uTable.getD m 0 : ℕ) := by
  interval_cases m
  · exact c_le_of_near (by norm_num) near_1 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_2 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_3 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_4 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_5 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_6 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_7 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_8 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_9 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_10 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_11 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_12 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_13 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_14 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_15 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_16 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_17 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_18 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_19 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_20 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_21 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_22 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_23 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_24 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_25 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_26 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_27 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_28 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_29 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_30 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_31 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_32 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_33 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_34 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_35 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_36 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_37 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_38 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_39 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_40 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_41 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_42 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_43 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_44 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_45 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_46 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_47 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_48 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_49 (by norm_num [uTable])
  · exact c_le_of_near (by norm_num) near_50 (by norm_num [uTable])

theorem uTable_symm : ∀ m ∈ List.range 101, uTable.getD ((101 - m) % 101) 0 = uTable.getD m 0 := by
  decide +kernel

/-- The table is an upper bound for all residues. -/
theorem c_le (m : ℕ) (hm : m < 101) : 2 ^ 20 * c (m : ZMod 101) ≤ (uTable.getD m 0 : ℕ) := by
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · have : c ((0 : ℕ) : ZMod 101) = 0 := by simp [c]
    rw [this]; simp
  rcases Nat.lt_or_ge 50 m with h | h
  · have h3 := c_le_half (101 - m) (by omega) (by omega)
    have h4 : ((101 - m : ℕ) : ZMod 101) = -(m : ZMod 101) := by
      rw [Nat.cast_sub hm.le, ZMod.natCast_self, zero_sub]
    have h5 := uTable_symm m (List.mem_range.2 hm)
    rw [Nat.mod_eq_of_lt (by omega)] at h5
    rwa [h4, c_neg, h5] at h3
  · exact c_le_half m h0 h

end Circulant101
