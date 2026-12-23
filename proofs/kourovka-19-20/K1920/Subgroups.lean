module

public import K1920.Entry
public import K1920.Part0
public import K1920.Part1
public import K1920.Part2
public import K1920.Part3
public import K1920.Part4
public import K1920.Part5
public import K1920.Part6
public import K1920.Part7

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false

open Finset

namespace K1920

/-! ### The table holds every subspace -/

inductive Tr : Type
  | leaf : Tr
  | node : Tr → ℕ → Tr → Tr

noncomputable def Tr.toList (t : Tr) : List ℕ :=
  @Tr.rec (fun _ => List ℕ) [] (fun _ m _ a b => a ++ m :: b) t

noncomputable def Tr.find (t : Tr) (x : ℕ) : Bool :=
  @Tr.rec (fun _ => Bool) false
    (fun _ m _ a b => cond (Nat.beq x m) true (cond (Nat.blt x m) a b)) t

theorem Tr.mem_of_find (t : Tr) (x : ℕ) (h : t.find x = true) : x ∈ t.toList := by
  induction t with
  | leaf => cases h
  | node l m r ihl ihr =>
    change x ∈ l.toList ++ m :: r.toList
    change cond (Nat.beq x m) true (cond (Nat.blt x m) (l.find x) (r.find x)) = true at h
    rw [List.mem_append, List.mem_cons]
    cases h1 : Nat.beq x m
    · rw [h1] at h
      cases h2 : Nat.blt x m
      · rw [h2] at h; exact Or.inr (Or.inr (ihr h))
      · rw [h2] at h; exact Or.inl (ihl h)
    · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h1))

def tree : Tr :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .leaf 1 .leaf) 3 .leaf) 5 (.node (.node .leaf 9 .leaf) 15 .leaf)) 17 (.node (.node (.node .leaf 33 .leaf) 51 .leaf) 65 (.node (.node .leaf 85 .leaf) 105 .leaf))) 129 (.node (.node (.node (.node .leaf 153 .leaf) 165 .leaf) 195 (.node (.node .leaf 255 .leaf) 257 .leaf)) 513 (.node (.node (.node .leaf 771 .leaf) 1025 .leaf) 1285 (.node (.node .leaf 1545 .leaf) 2049 .leaf)))) 2313 (.node (.node (.node (.node (.node .leaf 2565 .leaf) 3075 .leaf) 3855 (.node (.node .leaf 4097 .leaf) 4369 .leaf)) 4641 (.node (.node (.node .leaf 5185 .leaf) 6273 .leaf) 8193 (.node (.node .leaf 8481 .leaf) 8721 .leaf))) 9345 (.node (.node (.node (.node .leaf 10305 .leaf) 12291 .leaf) 13107 (.node (.node .leaf 15555 .leaf) 16385 .leaf)) 16705 (.node (.node (.node .leaf 17025 .leaf) 17425 .leaf) 18465 (.node .leaf 20485 .leaf))))) 21845 (.node (.node (.node (.node (.node (.node .leaf 23205 .leaf) 24585 .leaf) 26265 (.node (.node .leaf 26985 .leaf) 32769 .leaf)) 33153 (.node (.node (.node .leaf 33345 .leaf) 33825 .leaf) 34833 (.node (.node .leaf 36873 .leaf) 38505 .leaf))) 39321 (.node (.node (.node (.node .leaf 40965 .leaf) 42405 .leaf) 43605 (.node (.node .leaf 49155 .leaf) 50115 .leaf)) 52275 (.node (.node (.node .leaf 61455 .leaf) 65535 .leaf) 65537 (.node (.node .leaf 131073 .leaf) 196611 .leaf)))) 262145 (.node (.node (.node (.node (.node .leaf 327685 .leaf) 393225 .leaf) 524289 (.node (.node .leaf 589833 .leaf) 655365 .leaf)) 786435 (.node (.node (.node .leaf 983055 .leaf) 1048577 .leaf) 1114129 (.node (.node .leaf 1179681 .leaf) 1310785 .leaf))) 1572993 (.node (.node (.node (.node .leaf 2097153 .leaf) 2162721 .leaf) 2228241 (.node (.node .leaf 2359425 .leaf) 2621505 .leaf)) 3145731 (.node (.node (.node .leaf 3342387 .leaf) 3932355 .leaf) 4194305 (.node .leaf 4259905 .leaf)))))) 4325505 (.node (.node (.node (.node (.node (.node (.node .leaf 4456465 .leaf) 4718625 .leaf) 5242885 (.node (.node .leaf 5570645 .leaf) 5898405 .leaf)) 6291465 (.node (.node (.node .leaf 6684825 .leaf) 6881385 .leaf) 8388609 (.node (.node .leaf 8454273 .leaf) 8519745 .leaf))) 8650785 (.node (.node (.node (.node .leaf 8912913 .leaf) 9437193 .leaf) 9830505 (.node (.node .leaf 10027161 .leaf) 10485765 .leaf)) 10813605 (.node (.node (.node .leaf 11141205 .leaf) 12582915 .leaf) 12779715 (.node (.node .leaf 13369395 .leaf) 15728655 .leaf)))) 16711935 (.node (.node (.node (.node (.node .leaf 16777217 .leaf) 16843009 .leaf) 16908801 (.node (.node .leaf 17040385 .leaf) 17303553 .leaf)) 17829889 (.node (.node (.node .leaf 18882561 .leaf) 20987905 .leaf) 25198593 (.node (.node .leaf 33554433 .leaf) 33620481 .leaf))) 33685761 (.node (.node (.node (.node .leaf 33818625 .leaf) 34079745 .leaf) 34611201 (.node (.node .leaf 35655681 .leaf) 37781505 .leaf)) 41959425 (.node (.node (.node .leaf 50331651 .leaf) 50529027 .leaf) 51121155 (.node .leaf 53489667 .leaf))))) 62963715 (.node (.node (.node (.node (.node (.node .leaf 67108865 .leaf) 67175425 .leaf) 67241985 (.node (.node .leaf 67371265 .leaf) 67633665 .leaf)) 68173825 (.node (.node (.node .leaf 69238785 .leaf) 71307265 .leaf) 75505665 (.node (.node .leaf 83886085 .leaf) 84215045 .leaf))) 84544005 (.node (.node (.node (.node .leaf 89149445 .leaf) 94412805 .leaf) 100663305 (.node (.node .leaf 101058825 .leaf) 101254665 .leaf)) 106991625 (.node (.node (.node .leaf 110125065 .leaf) 134217729 .leaf) 134285313 (.node (.node .leaf 134349825 .leaf) 134480385 .leaf)))) 134742273 (.node (.node (.node (.node (.node .leaf 135299073 .leaf) 136331265 .leaf) 138420225 (.node (.node .leaf 142610433 .leaf) 150994953 .leaf)) 151389705 (.node (.node (.node .leaf 151587081 .leaf) 157310985 .leaf) 160469001 (.node (.node .leaf 167772165 .leaf) 168102405 .leaf))) 168428805 (.node (.node (.node (.node .leaf 173056005 .leaf) 178278405 .leaf) 201326595 (.node (.node .leaf 201526275 .leaf) 202113795 .leaf)) 204521475 (.node (.node (.node .leaf 213921795 .leaf) 251658255 .leaf) 252645135 (.node .leaf 267448335 .leaf))))))) 268435457 (.node (.node (.node (.node (.node (.node (.node (.node .leaf 268505089 .leaf) 268574721 .leaf) 268713985 (.node (.node .leaf 268992513 .leaf) 269484289 .leaf)) 270533121 (.node (.node (.node .leaf 272630785 .leaf) 276826113 .leaf) 285212689 (.node (.node .leaf 286331153 .leaf) 287449617 .leaf))) 289686545 (.node (.node (.node (.node .leaf 294160401 .leaf) 301989921 .leaf) 303178017 (.node (.node .leaf 304157217 .leaf) 306742305 .leaf)) 310659105 (.node (.node (.node .leaf 335544385 .leaf) 336871745 .leaf) 338199105 (.node (.node .leaf 339809345 .leaf) 344074305 .leaf)))) 402653313 (.node (.node (.node (.node (.node .leaf 404259201 .leaf) 405029505 .leaf) 406987905 (.node (.node .leaf 411113601 .leaf) 536870913 .leaf)) 536944641 (.node (.node (.node .leaf 537006081 .leaf) 537165825 .leaf) 537411585 (.node (.node .leaf 537920001 .leaf) 538968321 .leaf))) 541067265 (.node (.node (.node (.node .leaf 545260545 .leaf) 553648161 .leaf) 554832417 (.node (.node .leaf 555819297 .leaf) 558385185 .leaf)) 562332705 (.node (.node (.node .leaf 570425361 .leaf) 571548177 .leaf) 572657937 (.node .leaf 574916625 .leaf))))) 579355665 (.node (.node (.node (.node (.node (.node .leaf 603979905 .leaf) 605569665 .leaf) 606372225 (.node (.node .leaf 608311425 .leaf) 612443265 .leaf)) 671088705 (.node (.node (.node .leaf 672432705 .leaf) 673726785 .leaf) 675358785 (.node (.node .leaf 679613505 .leaf) 805306371 .leaf))) 805515267 (.node (.node (.node (.node .leaf 806141955 .leaf) 808452867 .leaf) 817892355 (.node (.node .leaf 855638067 .leaf) 858993459 .leaf)) 869059635 (.node (.node (.node .leaf 1006633155 .leaf) 1010615235 .leaf) 1019428035 (.node (.node .leaf 1073741825 .leaf) 1073823745 .leaf)))) 1073905665 (.node (.node (.node (.node (.node .leaf 1074008065 .leaf) 1074274305 .leaf) 1074791425 (.node (.node .leaf 1075841025 .leaf) 1077936385 .leaf)) 1082130945 (.node (.node (.node .leaf 1090519105 .leaf) 1091834945 .leaf) 1093150785 (.node (.node .leaf 1094795585 .leaf) 1099072065 .leaf))) 1107296385 (.node (.node (.node (.node .leaf 1108878465 .leaf) 1109661825 .leaf) 1111654785 (.node (.node .leaf 1115767425 .leaf) 1140850705 .leaf)) 1141982225 (.node (.node (.node .leaf 1143113745 .leaf) 1145311505 .leaf) 1149772305 (.node .leaf 1207959585 .leaf)))))) 1209173025 (.node (.node (.node (.node (.node (.node (.node .leaf 1210140705 .leaf) 1212686625 .leaf) 1216614945 (.node (.node .leaf 1342177285 .leaf) 1342525445 .leaf)) 1342873605 (.node (.node (.node .leaf 1347421445 .leaf) 1352665605 .leaf) 1426063445 (.node (.node .leaf 1431655765 .leaf) 1437248085 .leaf))) 1509949605 (.node (.node (.node (.node .leaf 1515890085 .leaf) 1520786085 .leaf) 1610612745 (.node (.node .leaf 1611042825 .leaf) 1611227145 .leaf)) 1616906505 (.node (.node (.node .leaf 1620051465 .leaf) 1711276185 .leaf) 1718000025 (.node (.node .leaf 1721329305 .leaf) 1761607785 .leaf)))) 1768515945 (.node (.node (.node (.node (.node .leaf 1771476585 .leaf) 2147483649 .leaf) 2147581953 (.node (.node .leaf 2147631105 .leaf) 2147753985 .leaf)) 2148012033 (.node (.node (.node .leaf 2148534273 .leaf) 2149581825 .leaf) 2151678465 (.node (.node .leaf 2155872513 .leaf) 2164260993 .leaf))) 2165840001 (.node (.node (.node (.node .leaf 2166629505 .leaf) 2168603265 .leaf) 2172748161 (.node (.node .leaf 2181038145 .leaf) 2182359105 .leaf)) 2183664705 (.node (.node (.node .leaf 2185331265 .leaf) 2189574465 .leaf) 2214592545 (.node .leaf 2215790625 .leaf))))) 2216789025 (.node (.node (.node (.node (.node (.node .leaf 2219315745 .leaf) 2223251745 .leaf) 2281701393 (.node (.node .leaf 2282850321 .leaf) 2283947025 .leaf)) 2286166545 (.node (.node (.node .leaf 2290618641 .leaf) 2415919113 .leaf) 2416336905 (.node (.node .leaf 2416545801 .leaf) 2422212105 .leaf))) 2425358601 (.node (.node (.node (.node .leaf 2516582505 .leaf) 2523502185 .leaf) 2526439785 (.node (.node .leaf 2566914201 .leaf) 2573624985 .leaf)) 2576980377 (.node (.node (.node .leaf 2684354565 .leaf) 2684723205 .leaf) 2685030405 (.node .leaf 2689600005 .leaf)))) 2694841605 (.node (.node (.node (.node (.node .leaf 2768240805 .leaf) 2774162085 .leaf) 2779096485 (.node (.node .leaf 2852126805 .leaf) 2857740885 .leaf)) 2863289685 (.node (.node (.node .leaf 3221225475 .leaf) 3221471235 .leaf) 3222024195 (.node (.node .leaf 3224374275 .leaf) 3233809155 .leaf))) 3271557315 (.node (.node (.node (.node .leaf 3275504835 .leaf) 3284386755 .leaf) 3422552115 (.node (.node .leaf 3425946675 .leaf) 3435934515 .leaf)) 4026531855 (.node (.node (.node .leaf 4027576335 .leaf) 4042264335 .leaf) 4278190335 (.node .leaf 4294967295 .leaf))))))))

def EL : List Ent := EL0 ++ EL1 ++ EL2 ++ EL3 ++ EL4 ++ EL5 ++ EL6 ++ EL7

/-- The marks of the 374 subspaces. -/
def ML : List ℕ := EL.map fun x => x.1

theorem tree_eq : tree.toList = ML := by decide +kernel

theorem ML_step : ML.all (fun m => (List.range 32).all fun v => tree.find (step m v)) = true := by
  decide +kernel

theorem ML_one : tree.find 1 = true := by decide +kernel

theorem ML_lt : ML.all (fun m => Nat.blt m (2 ^ 2 ^ 5)) = true := by decide +kernel

def incr (l : List ℕ) : Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true) (fun m _ ih p => Nat.blt p m && ih m) l 0

theorem ML_incr : incr ML = true := by decide +kernel

theorem incr_nodup (l : List ℕ) (h : incr l = true) : l.Nodup := by
  let g : List ℕ → ℕ → Bool := fun l =>
    @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => true) (fun m _ ih p => Nat.blt p m && ih m) l
  have key : ∀ l p, g l p = true → (∀ x ∈ l, p < x) ∧ l.Nodup := by
    intro l
    induction l with
    | nil => intro p _; exact ⟨by simp, List.nodup_nil⟩
    | cons m t ih =>
      intro p h
      change (Nat.blt p m && g t m) = true at h
      rw [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      have h1 := Nat.blt_eq.mp h1
      obtain ⟨h3, h4⟩ := ih m h2
      refine ⟨?_, List.nodup_cons.mpr ⟨fun h => lt_irrefl _ (h3 m h), h4⟩⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h1
      · exact h1.trans (h3 x hx)
  exact (key l 0 h).2

theorem ML_complete (W : Submodule F (X 5)) : ∃ m ∈ ML, Rep m W := by
  apply complete
  · rw [← tree_eq]; exact tree.mem_of_find _ ML_one
  · intro m hm v hv
    have h := List.all_eq_true.mp (List.all_eq_true.mp ML_step m hm) v (List.mem_range.mpr hv)
    rw [← tree_eq]; exact tree.mem_of_find _ h

/-- The number of partial isomorphisms of the example. -/
theorem card_piso_Gr : Nat.card (PIso Gr) = 2164260864 := by
  rw [card_piso, sum_parts ML (incr_nodup ML ML_incr)
    (fun m hm => Nat.blt_eq.mp (List.all_eq_true.mp ML_lt m hm)) ML_complete]
  unfold ML EL
  simp only [List.map_map, List.map_append, List.sum_append]
  have e : ∀ L : List Ent, (List.map (part ∘ fun x : Ent => x.1) L).sum =
      (L.map fun x => part x.1).sum := fun _ => rfl
  simp only [e, part0, part1, part2, part3, part4, part5, part6, part7]

end K1920
