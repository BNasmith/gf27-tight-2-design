# Lean certificate: a tight 2-design in the Cayley plane from GF(27)

This project certifies the paper "From GF(27) to a tight 2-design in the Cayley plane".
All definitions and proofs are in `CayleySimplex.lean`. The comment at the top of that file translates
the notation, lists the main theorems, says where each statement of the paper is proved, and says what is
not certified. The theorems carry the numbers of the paper, for example `lemma_4_1` and `theorem_A_4`.

## How to check it

1. Install Lean with `elan` (https://leanprover-community.github.io/get_started.html).
2. In this folder run

       lake exe cache get     (downloads a prebuilt Mathlib)
       lake build

   The versions are pinned: Lean 4.26.0 and Mathlib v4.26.0. After the download, the file itself takes
   one to two minutes.
3. The build ends with a list of the axioms used. It should show only `propext`, `Classical.choice`
   and `Quot.sound`, the three standard axioms of Lean.

For a second, independent run of Lean's kernel, use `lean4checker` (tag v4.26.0):

       lake env lean4checker CayleySimplex

## What to read

To trust `main_theorem` it is enough to read the definitions that it uses: `Oct` (the octonions, with
their product, conjugate and identity), `MatO`, `trO`, `jord`, `ipO`, `IsCayleyPoint`, `Q₁`, `Q₂` and
`TwoDesignTest`.

## What is not certified

* Hurwitz' theorem, which says that `Oct` is the algebra of octonions.
* The usual identification of points of OP² with hermitian idempotents of trace 1.
* Hoggar's theorem that a finite set of points of OP² is a 2-design exactly when it passes the test (4.2)
  of the paper, and the definition of "tight" in terms of the annihilator polynomial.
* The statements about the literature, and the remark in Section 4 that the 39 points are not isometric to
  those of Cohn, Kumar and Minton.
