module

public import Sun37.Primes

@[expose] public section
/-! # Zhi-Hong Sun's Conjecture 3.7 for every prime p < 200

`Sun37.Sun37 p` (file `Sun37/Defs.lean`) is the exact statement of Conjecture 3.7 of
Z.-H. Sun, AIMS Mathematics 7 (2022), p. 2742, for one prime p; the theorem below proves it for all
primes p < 200, p ≠ 2, 5, by computation in the kernel (no `native_decide`). -/
namespace Sun37
theorem sun37_lt (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (hB : p < 200) : Sun37 p := by
  interval_cases p
  all_goals (first | (norm_num at hp; done) | exact absurd rfl h2 | exact absurd rfl h5 | skip)
  exacts [sun37_3, sun37_7, sun37_11, sun37_13, sun37_17, sun37_19, sun37_23, sun37_29, sun37_31, sun37_37, sun37_41, sun37_43, sun37_47, sun37_53, sun37_59, sun37_61, sun37_67, sun37_71, sun37_73, sun37_79, sun37_83, sun37_89, sun37_97, sun37_101, sun37_103, sun37_107, sun37_109, sun37_113, sun37_127, sun37_131, sun37_137, sun37_139, sun37_149, sun37_151, sun37_157, sun37_163, sun37_167, sun37_173, sun37_179, sun37_181, sun37_191, sun37_193, sun37_197, sun37_199]
end Sun37
