# Lean proofs from the STEMularity project

This repository holds 88 machine-checked proofs in [Lean 4](https://lean-lang.org), written by the [STEMularity](https://github.com/gearashi/STEMularity) project. 83 of them settle a complete problem and 5 settle part of one. Each folder in [`proofs/`](proofs) is one problem, with its own README that shows the exact Lean statement.

## Please read this first

- **Written with AI.** The Lean files were written by an AI model (Claude, by Anthropic) working under the direction of [gearashi](https://github.com/gearashi).
- **Checked by computer.** Every file compiles with Lean 4.37.1 and Mathlib v4.37.1. No file uses `sorry`, `native_decide` or an added axiom. Every main theorem rests only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). Lean's separate checker `leanchecker` accepted every module.
- **Not refereed.** No outside mathematician has reviewed these files. Lean guarantees that each theorem follows from its definitions. Whether a statement says what the original question asks is for a reader to judge, and the per-problem READMEs are there to make that easy.
- **Most answers are not ours.** Many of these questions were first answered by other people. The last column of each table names them. What is ours is the Lean proof, and sometimes a different or shorter argument.
- **Only our own proofs are here.** Lean proofs by other people are linked, not copied.

If you find a mistake or a missing credit, please [open an issue](../../issues).

## Check the proofs yourself

You need [elan](https://github.com/leanprover/elan) (the Lean installer) and Python 3.

```
git clone https://github.com/gearashi/stemularity-lean-proofs
cd stemularity-lean-proofs
lake exe cache get                      # downloads the compiled Mathlib
lake build Kourovka1732                 # compiles one proof
python3 scripts/check.py Kourovka1732   # axioms and leanchecker for one proof
```

The library name of each proof is in its README and in [`proofs.json`](proofs.json). `lake build` compiles everything, which takes about an hour on four cores. A few proofs contain large finite computations and need up to 8 GB of memory for one file: `Derangement875`, `BrauerBound`, `Kourovka1920`, `Sun37`. If memory runs out, build those one at a time with `LEAN_NUM_THREADS=1 lake build <library>`. The checks take longer than the build for some of them, and the one for `Derangement875` needs about 10 GB.

## Kourovka Notebook

Questions from *Unsolved Problems in Group Theory. The Kourovka Notebook*, no. 21, edited by E. I. Khukhro and V. D. Mazurov ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)). The question column is a short paraphrase; the Notebook has the exact wording.

| No. | Question | Answer | Proof | Earlier and related work |
|---|---|---|---|---|
| 3.22 | Is the inverse limit of a directed system of non-zero finitely generated free abelian groups with onto maps always non-zero? Equivalently, does every non-zero abelian group whose finite subsets all lie in pure finitely generated free subgroups have a direct summand Z? | No, in ZFC | [kourovka-3-22](proofs/kourovka-3-22) | Examples were published before: K. Eda (1988), R. Göbel and S. Shelah (1995). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 8.75 | In a finite primitive permutation group, is there for any two different points a fixed-point-free element taking the first to the second? | No, not always (the group ³D₄(2) in degree 4,064,256) | [kourovka-8-75](proofs/kourovka-8-75) | P. Müller, [arXiv:2304.08459](https://arxiv.org/abs/2304.08459) |
| 9.41 a) | Is there, for each finite k ≥ 2, a permutation group transitive on k-sections but not on ordered k-sections? | Yes | [kourovka-9-41a](proofs/kourovka-9-41a) | The group is P. M. Neumann's (letter of 1989, cited in the Notebook) |
| 9.43 a) | Are the projective planes built from the groups of 8.73 always Galois planes? | No (a plane of order 9) | [kourovka-9-43a](proofs/kourovka-9-43a) | The Notebook records the answer from a letter; the proof here is our own |
| 10.13 | Is there a massive set of independent words in the free group of rank 2? | No; the growth is at most √3 | [kourovka-10-13](proofs/kourovka-10-13) | L. Koch-Hyde and É. Olive, [arXiv:2609.00382](https://arxiv.org/abs/2609.00382). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 10.46 | Over an associative ring, can one always find two transvections whose double commutator with a given matrix is unipotent? | No for noncommutative rings, every n ≥ 2; yes for commutative rings, n ≥ 3 | [kourovka-10-46](proofs/kourovka-10-46) | K. Muliarchyk (preprint, 2026) and I. Chinyere, [arXiv:2609.17006](https://arxiv.org/abs/2609.17006). The proof here goes a different way |
| 11.9 | Is there a non-soluble finite group whose permutation-type characters are linearly independent? | No; they are independent exactly for cyclic groups | [kourovka-11-9](proofs/kourovka-11-9) | M. Brescia, E. Ingrosso and M. Trombetti, [arXiv:2608.16957](https://arxiv.org/abs/2608.16957). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 11.116 | Does the subgroup lattice of a Chernikov group without a product of two quasicyclic groups over the same prime have finite dimension? | Yes; at most 2rm if some subgroup of index m is a direct product of r ≥ 1 quasicyclic groups for different primes | [kourovka-11-116](proofs/kourovka-11-116) | M. Kinyon and J. Urban, [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), Section 3.9. [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 14.72 | If a finite cyclic p-group acts on a regular affine variety and the fixed points form a hypersurface, is the quotient regular? | No | [kourovka-14-72](proofs/kourovka-14-72) | M. Kinyon and J. Urban, [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), Section 3.14. The counterexample here is a different one |
| 14.85 | Is an endomorphism of a free metabelian group of finite rank that keeps primitive elements primitive always an automorphism? | Yes | [kourovka-14-85](proofs/kourovka-14-85) | V. Ionin and A. Semidetnov, [arXiv:2608.29219](https://arxiv.org/abs/2608.29219), Section 1. The proof here is shorter |
| 14.103 | V. P. Shunkov: under a Frobenius condition on ⟨a, bᵍ⟩, do the kernels of all Frobenius subgroups with complement ⟨a⟩ generate a subgroup that meets ⟨a⟩ trivially? | No, in both printed versions of the question | [kourovka-14-103](proofs/kourovka-14-103) | The Notebook records the answer "no" from a letter of A. I. Sozutov (2002). The counterexample here is our own; the file also shows that the example printed there does not satisfy the hypotheses as printed |
| 15.80 | If a topological group splits into countably many dense subsets, does it have an expansive sequence? | No (a countable Hausdorff abelian example) | [kourovka-15-80](proofs/kourovka-15-80) | S. Corson and I. V. Protasov (letters of 2025, cited in the Notebook). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 16.35 | Is every finitely presented soluble group nilpotent-by-nilpotent-by-finite? | No; for every prime p a group of derived length 3 | [kourovka-16-35](proofs/kourovka-16-35) | V. V. Bludov (letter of 2007, cited in the Notebook). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 17.32 | In a free group of rank n, if w, φ(w), …, φⁿ(w) generate, do the first n of them generate? | No; true in rank n exactly when n ≤ 1 | [kourovka-17-32](proofs/kourovka-17-32) | V. Ionin and A. Semidetnov, [arXiv:2608.29219](https://arxiv.org/abs/2608.29219), and O. Kharlampovich (note, 2026). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 17.33 | Do the quasi-identities of the Klein bottle group follow from those in finitely many variables? | No | [kourovka-17-33](proofs/kourovka-17-33) | M. Kinyon and J. Urban, [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), Section 3.24 |
| 18.48 | Do only finitely many integers occur as orders of products of two class transpositions? | Yes; every finite order divides 840, and 840 occurs | [kourovka-18-48](proofs/kourovka-18-48) | A. Iskra, [arXiv:2610.01793](https://arxiv.org/abs/2610.01793). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 18.50 | For every k from 1 to n!, are there n distinct group elements with exactly k different permuted products? | Yes, even in a finite group | [kourovka-18-50](proofs/kourovka-18-50) | W. van Doorn, E. Judin, P. Monticone and D. Morrison, [arXiv:2607.17477](https://arxiv.org/abs/2607.17477), Theorem 3.1, with their own [Lean proof](https://github.com/pitmonticone/Kourovka) |
| 18.59 | Is there a periodic group with all involutions conjugate and every involution centralizer C₂ × L₂(P), P infinite locally finite of characteristic 2? | No | [kourovka-18-59](proofs/kourovka-18-59) | K. Muliarchyk (preprint, 2026). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 18.60 | Does the automorphism group of an infinite countable elementary abelian 2-group have a subgroup that is transitive on non-zero elements and whose point stabilizers act like the multiplicative group of a locally finite field? | No | [kourovka-18-60](proofs/kourovka-18-60) | K. Muliarchyk (preprint, 2026). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 18.92 | Is there a non-algebraic, and is there a non-modular, complete lattice of formations of finite groups? | Yes to both, with one lattice | [kourovka-18-92](proofs/kourovka-18-92) | M. Kinyon and J. Urban, [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), Section 3.29. [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 19.20 | If a finite group has as many endomorphisms as partial isomorphisms, must it be abelian? | No (a group of order 512) | [kourovka-19-20](proofs/kourovka-19-20) | K. Muliarchyk (preprint, 2026); the example here was found separately and has the same order |
| 19.94 | If two elements of a free metabelian group have the same distribution on all finite metabelian groups, does an automorphism carry one to the other? | No for every rank n ≥ 2, yes for n ≤ 1 | [kourovka-19-94](proofs/kourovka-19-94) | V. Ionin and A. Semidetnov, [arXiv:2608.29219](https://arxiv.org/abs/2608.29219), Section 2 |
| 20.27 | Does a p-element whose class size has the largest p-part force a normal p-complement? | No; there is an example for every prime p | [kourovka-20-27](proofs/kourovka-20-27) | B. Sambale (letter of 2022, cited in the Notebook). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 20.30 | Is the order of a perfect centreless finite group at most the square of its largest class size? | No, and no polynomial bound works | [kourovka-20-30](proofs/kourovka-20-30) | K. Muliarchyk (preprint, 2026). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 20.90 | Is there a finitely generated infinite profinite group, not prosoluble, whose centralizers are all pronilpotent? | Yes | [kourovka-20-90](proofs/kourovka-20-90) | M. Kinyon and J. Urban, [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof |
| 20.122 | For nilpotent subgroups A, B, C of a finite group, do the minimal intersections A ∩ Bˣ ∩ Cʸ lie in the Fitting subgroup? c) The same for soluble groups | No to a), b) and c); a group of order 384 | [kourovka-20-122](proofs/kourovka-20-122) | M. Kinyon and J. Urban, [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), Section 3.38. The example here is smaller |
| 20.125 | Is there a non-abelian group with a Rota–Baxter operator that is surjective but not injective? | Yes; also two-generated and perfect examples | [kourovka-20-125](proofs/kourovka-20-125) | W. van Doorn, E. Judin, P. Monticone and D. Morrison, [arXiv:2607.17477](https://arxiv.org/abs/2607.17477), Theorem 5.1, with their own [Lean proof](https://github.com/pitmonticone/Kourovka) |
| 21.18 | If a finite group is a product A₁A₂A₃ with unique factorization, does \|A₂\| divide the order of the subgroup A₂ generates? | No (the alternating group A₄) | [kourovka-21-18](proofs/kourovka-21-18) | M. Kabenyuk, [arXiv:2102.08605](https://arxiv.org/abs/2102.08605) |
| 21.24 | If the power graph of a finite group is a cograph, is it chordal? | Yes, for infinite groups too | [kourovka-21-24](proofs/kourovka-21-24) | M. Rundström (note, January 2026), then W. van Doorn, E. Judin, P. Monticone and D. Morrison, [arXiv:2607.17477](https://arxiv.org/abs/2607.17477), Theorem 7.1 |
| 21.88 | Is there a non-abelian group of odd order in which two elements commute with probability 1/17? | No | [kourovka-21-88](proofs/kourovka-21-88) | J. De Caro, [Zenodo](https://doi.org/10.5281/zenodo.21538839), and B. Beyer de Ryke, [arXiv:2608.03003](https://arxiv.org/abs/2608.03003). The proof here avoids the two theorems the latter cites |
| 21.92 | Is the number of irreducible p-Brauer characters bounded by the largest class number of a subgroup of order prime to p? | No (PSL₃(4).6 with p = 5) | [kourovka-21-92](proofs/kourovka-21-92) | H. P. Tong-Viet (letter of 2026, cited in the Notebook) |
| 21.97 | Is every positive rational number of the form \|Aut G\|/\|G\| for a finite group G? | Yes | [kourovka-21-97](proofs/kourovka-21-97) | S. Sureaux (preprint, 2026). The groups used here are different |
| 21.99 | In a finite transitive group, can all elements taking one point to another fix exactly one point? | Yes, so the conjecture is false (degree 23,437,500) | [kourovka-21-99](proofs/kourovka-21-99) | K. Muliarchyk (preprint, 2026) |
| 21.115 | If n cosets do not cover a finite group G, are at least \|G\|/2ⁿ elements left over? | Yes, and the bound is sharp | [kourovka-21-115](proofs/kourovka-21-115) | B. Sambale, [arXiv:2609.09052](https://arxiv.org/abs/2609.09052), and DannyExperiments, [Zenodo](https://doi.org/10.5281/zenodo.21762471) |

## Conjectures and questions from papers, books and lists

| Problem | Question | Answer | Proof | Earlier and related work |
|---|---|---|---|---|
| [OEIS A058128](https://oeis.org/A058128) | For even n, is (nⁿ − n)/(n − 1)² always a prime or a weak Fermat pseudoprime to base n (D. Rotondo)? | Yes | [oeis-a058128](proofs/oeis-a058128) | Also [TheoremDB P12749](https://theoremdb.org/statements/P12749) |
| [OEIS A057923](https://oeis.org/A057923) | Does the greedy bitwise-or sequence satisfy a(n+2) > a(n) for all n (R. Israel)? | Yes | [oeis-a057923](proofs/oeis-a057923) | A solution was submitted before at [TheoremDB P12447](https://theoremdb.org/statements/P12447) |
| [Open Problem Garden](https://www.openproblemgarden.org/) | Is S(S(f)) = S(f) for every endoreloid f (V. Porton)? | No | [porton-reloids-idempotent](proofs/porton-reloids-idempotent) | [Left to Solve](https://github.com/lefttosolve2/open-math-agents) has a separate Lean disproof |
| [Open Problem Garden](https://www.openproblemgarden.org/op/what_outer_reloids_are_equal_to_inner_ones) | Which outer reloids are equal to inner ones (V. Porton)? | Exactly those where every binary relation above f contains a finite union of rectangles above f, plus a second criterion below the first weakly inaccessible cardinal | [porton-outer-inner-reloids](proofs/porton-outer-inner-reloids) | [Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/193133) has a separate Lean proof of the first criterion |
| Scottish Book, Problem 151 | Is there a non-zero harmonic function on a region containing a cube that vanishes on all its edges (R. Wavre)? | Yes, a polynomial | [scottish-book-151](proofs/scottish-book-151) | I. Vasilyev, [arXiv:2506.24116](https://arxiv.org/abs/2506.24116) |
| Arnold's Problems, 1997-3 | If dα = α ∧ β on the disk and α is non-zero on the boundary and zero along it, must dβ vanish somewhere (A. A. Agrachev, M. Ya. Zhitomirskii)? | No (an explicit pair on the disk) | [arnold-1997-3](proofs/arnold-1997-3) | We found no earlier answer in print |
| M. Talagrand's operator cotype problem | Is the Rademacher cotype constant bounded by the Gaussian one and the (q,1)-summing norm? | No, for every q ≥ 2 | [talagrand-operator-cotype](proofs/talagrand-operator-cotype) | X. Wu, [arXiv:2609.19731](https://arxiv.org/abs/2609.19731) |
| Weak Pach–Tardos conjecture | Is Ex(n, P) ≤ n^(1+o(1)) for every acyclic 0-1 pattern P? | Yes, even n·2^(C√log n) | [weak-pach-tardos](proofs/weak-pach-tardos) | L. Gishboliner and X. Li, [arXiv:2609.20726](https://arxiv.org/abs/2609.20726) |
| Pebody's conjecture | For even n > 10, is 4 the least k for which the k-deck determines every subset of Z/nZ up to translation? | Yes | [pebody-four-deck](proofs/pebody-four-deck) | O. Babanskyy ([repository](https://github.com/aconsciousfractal), 2026) |
| Ryser's conjecture, r = 4, ν = 2 | Does every 4-partite 4-uniform hypergraph with matching number 2 have a cover of 6 vertices? | Yes | [ryser-four-partite](proofs/ryser-four-partite) | P. White, [arXiv:2609.14281](https://arxiv.org/abs/2609.14281); K. Kitamura has a separate [Lean proof](https://github.com/KitaKen1/ryser-4partite-nu3) |
| Bilu–Linial signing conjecture | Does every d-regular graph have a signing with all eigenvalues in [−2√(d−1), 2√(d−1)]? | No, for every d ≥ 3 | [bilu-linial-signings](proofs/bilu-linial-signings) | Z. Xu, [arXiv:2609.15591](https://arxiv.org/abs/2609.15591) (d = 3), and J. Beiruty, [arXiv:2611.37383](https://arxiv.org/abs/2611.37383) |
| One-dimensional sub-Gaussian comparison | What is the least C for which a 1-sub-Gaussian variable is below √C times a Gaussian in convex order? | C = π/2 | [sub-gaussian-convex-order](proofs/sub-gaussian-convex-order) | Y. Zhang, [arXiv:2604.26819](https://arxiv.org/abs/2604.26819) |
| Fel's conjecture on syzygies | Does Fel's formula for the degree sums of syzygies hold for every numerical semigroup? | Yes | [fel-syzygies](proofs/fel-syzygies) | E. Chen, K. Lau, S. Lee, K. Ono, J. Zhang and others, [J. Combin. Theory Ser. A 224 (2026)](https://doi.org/10.1016/j.jcta.2026.106237), with their own Lean proof |
| Ballantine–Beck–Feigon–Maurischat conjecture | Is the ternary partition polynomial at 1 given by 3 to the power v₃(n!)? | Yes | [ternary-partition-polynomial](proofs/ternary-partition-polynomial) | E. Chen, K. Ono and J. Zhang, [arXiv:2605.21718](https://arxiv.org/abs/2605.21718), with [AxiomMath's Lean proof](https://github.com/AxiomMath/PartitionPolynomial) |
| Pasch switches on STS(15) | What are the components and diameters of the Pasch-switch graph on the 80 Steiner triple systems of order 15? | Two components, 79 systems with diameter 11 and one alone | [sts15-pasch-switch-graph](proofs/sts15-pasch-switch-graph) | [TheoremDB P2788](https://theoremdb.org/statements/P2788). Components: P. B. Gibbons (1976). Diameter: S. Nefedov, [SSRN](https://doi.org/10.2139/ssrn.7619659). The file also proves the classification into 80 |

## TheoremDB problems

Finite or explicit problems from [TheoremDB](https://theoremdb.org). Most of these values were known or already submitted there; what is new here is the Lean proof of the exact statement.

| Problem | Question | Answer | Proof | Earlier and related work |
|---|---|---|---|---|
| [P2572](https://theoremdb.org/statements/P2572) | Least size of a binary decision diagram, over all variable orders, for the middle bit of 6-bit multiplication | 134 inner nodes | [obdd-middle-bit-6](proofs/obdd-middle-bit-6) | Answered before at TheoremDB; the value 136 with sinks is in [OEIS A324585](https://oeis.org/A324585) |
| [P2570](https://theoremdb.org/statements/P2570) | Least number of leaves of a decision tree for connectivity of 6-vertex graphs | 1,693 | [decision-tree-connectivity-6](proofs/decision-tree-connectivity-6) | Answered before at TheoremDB |
| [P2636](https://theoremdb.org/statements/P2636) | Least size of A with A − A = Z/127Z | 13 | [difference-cover-z127](proofs/difference-cover-z127) | Known by computation: D. Wiedemann (1992), H. Haanpää (2004) |
| [P5068](https://theoremdb.org/statements/P5068) | Independence number of the circulant graph C(1229; 1, 6) | 526 | [independence-c1229-1-6](proofs/independence-c1229-1-6) | Also covered by A. Laouar, I. Bouchemakh and É. Sopena, [arXiv:2102.04094](https://arxiv.org/abs/2102.04094) |
| [P4510](https://theoremdb.org/statements/P4510) | Independence number of C(457; 1, 3) | 227 | [independence-c457-1-3](proofs/independence-c457-1-3) | Also covered by A. Laouar, I. Bouchemakh and É. Sopena, [arXiv:2102.04094](https://arxiv.org/abs/2102.04094) |
| [P4992](https://theoremdb.org/statements/P4992) | Independence number of C(1009; 1, 4) | 403 | [independence-c1009-1-4](proofs/independence-c1009-1-4) | Also covered by A. Laouar, I. Bouchemakh and É. Sopena, [arXiv:2102.04094](https://arxiv.org/abs/2102.04094) |
| [P5064](https://theoremdb.org/statements/P5064) | Independence number of C(1217; 1, 4) | 486 | [independence-c1217-1-4](proofs/independence-c1217-1-4) | Also covered by A. Laouar, I. Bouchemakh and É. Sopena, [arXiv:2102.04094](https://arxiv.org/abs/2102.04094) |
| [P3834](https://theoremdb.org/statements/P3834) | Domination number of C(239; 1, 7) | 49 | [domination-c239-1-7](proofs/domination-c239-1-7) | Answered before at TheoremDB |
| [P3836](https://theoremdb.org/statements/P3836) | Domination number of C(241; 1, 8) | 50 | [domination-c241-1-8](proofs/domination-c241-1-8) | Answered before at TheoremDB |
| [P2598](https://theoremdb.org/statements/P2598) | Are the numbers of symmetric n × n matrices over GF(2) of each rank log-concave for n ≤ 50? | Yes, for every n | [symmetric-binary-rank-counts](proofs/symmetric-binary-rank-counts) | Answered before at TheoremDB |
| [P2440](https://theoremdb.org/statements/P2440) | Largest \|det\| of a zero-diagonal symmetric 0-1 Toeplitz matrix of order 20 | 23,003,136, reached once | [toeplitz-determinant-20](proofs/toeplitz-determinant-20) | Answered before at TheoremDB |
| [P2584](https://theoremdb.org/statements/P2584) | Number of labelled graphs on 8 vertices with a Hamiltonian cycle | 151,676,112 | [hamiltonian-graphs-8](proofs/hamiltonian-graphs-8) | Known value, [OEIS A326208](https://oeis.org/A326208) |
| [P3606](https://theoremdb.org/statements/P3606) | Longest orbit of 0 under a unitriangular affine map on (Z/4Z)⁵ | 16 | [affine-orbit-z4-5](proofs/affine-orbit-z4-5) | Answered before at TheoremDB |
| [P3638](https://theoremdb.org/statements/P3638) | Longest cycle of x ↦ x⁵ + b on F₆₅₅₃₇ | 65,537 (b = 7460) | [quintic-cycle-f65537](proofs/quintic-cycle-f65537) | Answered before at TheoremDB |
| [P2662](https://theoremdb.org/statements/P2662) | Most constants c for which x⁵ + ax² + bx + c is irreducible over F₁₀₁ | 29 | [quintic-shifts-f101](proofs/quintic-shifts-f101) | Answered before at TheoremDB |
| [P3590](https://theoremdb.org/statements/P3590) | Most pairwise anticommuting invertible symmetric 4 × 4 matrices over F₃ | 3 | [anticommuting-f3](proofs/anticommuting-f3) | Answered before at TheoremDB |
| [P3620](https://theoremdb.org/statements/P3620) | Least support of a primitive idempotent of F₂[C₃₁ × C₃₁] | 496 | [sparsest-idempotent-c31](proofs/sparsest-idempotent-c31) | Answered before at TheoremDB |
| [P2516](https://theoremdb.org/statements/P2516) | Sharp Dirichlet–Poincaré constant on [0,1] with zero mean and zero first moment | 4z² with tan z = z, about 80.7629 | [dirichlet-poincare-two-moments](proofs/dirichlet-poincare-two-moments) | Known in an equivalent form since M. Janet (1931) |
| [P2628](https://theoremdb.org/statements/P2628) | Largest zero-sum-free subset of the unit sphere over F₇ | 13 points | [zero-sum-free-sphere-f7](proofs/zero-sum-free-sphere-f7) | Answered before at TheoremDB |
| [P11344](https://theoremdb.org/statements/P11344) | Do the 100 consecutive primes from 797 to 1493 fill a 10 × 10 magic square? | Yes, with sum 11,426 | [magic-square-primes-11426](proofs/magic-square-primes-11426) | B. Yoo, [Zenodo](https://doi.org/10.5281/zenodo.22324922) |
| [P2676](https://theoremdb.org/statements/P2676) | Most spanning trees of a 10-regular circulant graph on 101 vertices | A 97-digit number, reached by S = {1, 15, 18, 22, 27} | [spanning-trees-circulant-101](proofs/spanning-trees-circulant-101) | Answered before at TheoremDB |
| [P2518](https://theoremdb.org/statements/P2518) | Best symmetric equal-weight 3-point rule for a bounded second derivative | a = (8√14 − 29)/6 | [three-point-quadrature](proofs/three-point-quadrature) | Answered before at TheoremDB |
| [P2602](https://theoremdb.org/statements/P2602) | Multiplicative complexity of "at least 3 of 6" | 4 | [threshold-3-of-6-circuits](proofs/threshold-3-of-6-circuits) | J. Boyar and R. Peralta, [Theoret. Comput. Sci. 396 (2008)](https://doi.org/10.1016/j.tcs.2008.01.030) |
| [P2600](https://theoremdb.org/statements/P2600) | Shortest binary word containing all 30 Lyndon words of length 8 | 94 letters | [lyndon-superstring-8](proofs/lyndon-superstring-8) | J. Shahbazian at TheoremDB |
| [P3692](https://theoremdb.org/statements/P3692) | Expected number of leaves of a uniform spanning tree of the 12 × 12 grid | An exact fraction, about 41.8751 | [spanning-tree-leaves-grid](proofs/spanning-tree-leaves-grid) | Answered before at TheoremDB |
| [P2502](https://theoremdb.org/statements/P2502) | Least dilation of a spanning tree on the corners of a regular nonagon | 2 + 4 cos(π/9) | [nonagon-tree-dilation](proofs/nonagon-tree-dilation) | Answered before at TheoremDB |
| [P3670](https://theoremdb.org/statements/P3670) | Sharp bound for \|p′(0)\| of a degree-12 polynomial with \|p(k/64)\| ≤ 1 for all integers \|k\| ≤ 64 | 7735969990516529/702570300807375 | [discrete-markov-degree-12](proofs/discrete-markov-degree-12) | Answered before at TheoremDB |
| [P2624](https://theoremdb.org/statements/P2624) | Is there a 14-element set in Z/100Z in which every non-zero difference occurs at most twice? | No; the largest has 13 elements | [difference-multiplicity-z100](proofs/difference-multiplicity-z100) | Answered before at TheoremDB |
| [P2556](https://theoremdb.org/statements/P2556) | Does the domination number of 3 × n knight graphs satisfy g(n+6) = g(n) + 4? | Yes, for every n ≥ 9 | [knight-domination-3xn](proofs/knight-domination-3xn) | Answered before at TheoremDB |
| [P2510](https://theoremdb.org/statements/P2510) | Is the clique complex of (Z/7)² at Lee distance ≤ 2 homotopy equivalent to the torus? | Yes, and for every n ≥ 7 | [lee-rips-7x7-torus](proofs/lee-rips-7x7-torus) | H. Adams, A. Adetowubo, H. Barriga-Acosta, Z. Feng and J. Sterling, Mediterr. J. Math. 22 (2025) |
| [P3646](https://theoremdb.org/statements/P3646) | Largest subset of the 10 × 10 grid with at most five distances | 9 points | [five-distance-grid-10](proofs/five-distance-grid-10) | Answered before at TheoremDB |
| [P2536](https://theoremdb.org/statements/P2536) | Does the chance that a random permutation has no neighbouring consecutive values grow with n? | Yes, for every n ≥ 4 | [no-adjacent-consecutive](proofs/no-adjacent-consecutive) | Answered before at TheoremDB |
| [P3584](https://theoremdb.org/statements/P3584) | Largest dimension of a ternary self-orthogonal code of length 14 and distance ≥ 9 | 3 | [ternary-self-orthogonal-14](proofs/ternary-self-orthogonal-14) | Answered before at TheoremDB |
| [P2448](https://theoremdb.org/statements/P2448) | Is ∏ (1 + xᵏ + x²ᵏ), k ≤ n, unimodal for large n? | Yes, exactly for n not in {2, 4, 6, 8, 9, 10} | [ternary-subset-sums-unimodal](proofs/ternary-subset-sums-unimodal) | Related earlier work: G. Almkvist, [J. Number Theory 32 (1989)](https://doi.org/10.1016/0022-314X(89)90096-6) |

## Partial results

These files prove **part** of the problem only. The table says which part.

| Problem | Question | What is proved | Proof | Earlier and related work |
|---|---|---|---|---|
| Laplacian S(n,n) conjecture | No graph on n ≥ 2 vertices has Laplacian spectrum {0, 1, …, n−1} | Proved here for every n except 8, 9, 12, 16, 20, 21, 24, 25, 28 | [laplacian-snn-partial](proofs/laplacian-snn-partial) | The full proof, with computer certificates for the missing orders, is N. Johnston's, [arXiv:2609.26895](https://arxiv.org/abs/2609.26895) |
| Z.-H. Sun's Conjecture 3.5 | A congruence modulo p² for an Apéry-like sum | Proved here for all primes 3 < p < 200 | [sun-3-5-partial](proofs/sun-3-5-partial) | General proof claimed by O. Babanskyy ([repository](https://github.com/aconsciousfractal/Sun-3-5-Supercongruence)) |
| Z.-H. Sun's Conjecture 3.6 | Two Apéry-like sums modulo p² | Proved here for all odd primes p < 200 | [sun-3-6-partial](proofs/sun-3-6-partial) | General proof claimed by O. Babanskyy ([repository](https://github.com/aconsciousfractal/Sun-3-6-Supercongruence)) |
| Z.-H. Sun's Conjecture 3.7 | Two Apéry-like sums modulo p² at discriminant −20 | Proved here for all primes p < 200 except 2 and 5 | [sun-3-7-partial](proofs/sun-3-7-partial) | General proof claimed by O. Babanskyy ([repository](https://github.com/aconsciousfractal/Sun-3-7-Supercongruence)) |
| [AimPL, Representation stability, 2.2](http://aimpl.org/repnstability/2/) | H₁ of configuration spaces of the cylinder as an FI₂-module | Only the algebra is proved here: the extension of the two modules does not split | [cylinder-fi2-partial](proofs/cylinder-fi2-partial) | J. Ellenberg asked the question; the topological part is not in Lean |

## Lean proofs by other people

For several of these problems there is also a Lean proof by someone else. They are worth reading next to ours:

- [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean): many Kourovka Notebook problems.
- [pitmonticone/Kourovka](https://github.com/pitmonticone/Kourovka): W. van Doorn, E. Judin, P. Monticone and D. Morrison, problems 3.46, 18.50, 20.125, 21.8 and 21.24.
- [AxiomMath/PartitionPolynomial](https://github.com/AxiomMath/PartitionPolynomial): reciprocals of partition polynomials.
- [KitaKen1/ryser-4partite-nu3](https://github.com/KitaKen1/ryser-4partite-nu3): Ryser's conjecture for 4-partite hypergraphs.
- [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents): the Left to Solve community.

## How the files are laid out

- `proofs/<problem>/`: one Lean library per problem. Every file is a Lean `module` and imports only Mathlib or files of the same folder.
- `proofs.json`: the list of problems, libraries, modules and main theorems, for scripts.
- `scripts/check.py`: prints the axioms of the main theorems and runs `leanchecker` on each module.

Some files were first written for an earlier Lean version and were adapted to 4.37.1. The theorem statements did not change in that step, except that Mathlib now writes the derivative of a power series without naming the ring (`proofs/fel-syzygies`).

## Licence

The Lean files, scripts and texts in this repository are under the [MIT licence](LICENSE). One statement in `proofs/dirichlet-poincare-two-moments` is quoted from TheoremDB, which publishes its records under CC0.
