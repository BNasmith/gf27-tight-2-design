# From GF(27) to a tight 2-design in the Cayley plane

**Benjamin Nasmith**

This repository contains the paper *From GF(27) to a tight 2-design in the Cayley plane* ([arXiv 2612.3554](https://arxiv.org/abs/2612.35542v1)) and a Lean 4
proof that certifies its results.

## Abstract

The Cayley plane contains tight 2-designs that are also maximal simplices: sets of 27 points with all
pairwise inner products equal to 4/13. Cohn, Kumar and Minton proved this with computer assistance, but
their proof does not give exact coordinates for any example. We construct an example by hand from the
finite field GF(27). The elements of this field are the points of the affine space AG(3,3), whose 117
lines are the sets of three distinct elements that add to zero. The arithmetic of the field colours these
lines with the three cube roots of unity. From this colouring we construct a symmetric trilinear form on a
vector space with basis vectors indexed by GF(27). The corresponding cubic form is the determinant of the
Albert algebra. In this basis, the points of the Cayley plane are the solutions of one quadratic equation
for each element of the field, and a highly symmetric solution gives a tight 2-design.

## Acknowledgement of the use of AI

This paper is my first serious attempt to use an AI model as a research tool. I tried to follow the spirit
of [*A severe misalignment of AI in mathematics*](https://mathandai.org/): to answer a question that had
eluded me, in a way that leads to better understanding. The paper was developed in extended conversations
with Claude, an AI model made by Anthropic: Claude Sonnet 5.5 for the first numerical search, and Claude
Opus 5.5 from then on. Claude contributed mathematics as well as writing, and the process deserves a
transparent description.

I asked Claude to find a tight 2-design in OP², something I sought to do (without success) during my
[doctoral work](https://hdl.handle.net/11264/1423). Claude proposed looking for one as an orbit of a
subgroup (ℤ/3)³ of F₄, found a first example by a numerical search, and identified exact coordinates for
it. I checked this example in GAP, but it was messy. I asked Claude to use the 27 points themselves as a
basis of the Albert algebra, hoping for structure constants in a number field of lower degree over the
rationals, and to search for simpler examples in these coordinates. Claude looked for a point fixed by an
element of order 13, and noticed that this symmetry is multiplication by the nonzero squares of GF(27). I
then asked whether the Albert algebra has a basis indexed by GF(27) that would simplify the example. This,
after many refinements, led to the construction in this paper.

My task was to turn a correct but opaque example into one that can be explained. I asked for the
construction to be expressed in the arithmetic of GF(27) and the geometry of AG(3,3), for the algebra to
come from a symmetric trilinear form on the coloured lines, and for an explicit map to the octonionic
matrices. I recognised that the 13 Jordan frames give a 39-point design, and placed it before the tight
one. Claude wrote the first draft, produced the figures, and supplied various proofs for me to choose
between. I revised the text section by section, questioning arguments, rewriting passages and rejecting
several of Claude's proposals.

Claude made some mistakes in the exploratory work, which were caught by further questions or computation.
The results presented here do not rest on its authority. The proofs are written to be checked by hand.
Claude tested the main identities in exact arithmetic, and I ran some tests of my own in GAP. One
statement, that our 39 points are not isometric to those of
[Cohn, Kumar and Minton](https://doi.org/10.2140/gt.2016.20.1289), rests on a computer calculation by
Claude and is not proved here (which a reader could easily repeat). Claude also wrote a Lean proof, with
the Mathlib library, that certifies the lemmas, propositions and theorems of this paper. It takes the
hermitian idempotents of trace 1 as the points of OP², and it does not certify results quoted from the
literature, such as the 2-design test (4.2). The choice of what to present is mine, and I take
responsibility for the content of the paper, including any errors that remain.

## Contents

- [`paper/main.tex`](paper/main.tex): the LaTeX source of the paper.
- [`arXiv_submission.pdf`](arXiv_submission.pdf): the paper as submitted to arXiv.
- [`lean/`](lean/): the Lean proof.

## Lean proof

The [`lean/`](lean/) folder holds a Lean 4 proof, built on Mathlib, that certifies the lemmas,
propositions and theorems of the paper. Its theorems carry the paper's numbers, such as `lemma_4_1` and
`theorem_A_4`. Lean 4.26.0 and Mathlib v4.26.0 are pinned. To check the proof:

```sh
cd lean
lake exe cache get
lake build
```

The proof takes the hermitian idempotents of trace 1 as the points of the Cayley plane. It does not
certify results quoted from the literature, such as Hoggar's 2-design test. See
[`lean/README.md`](lean/README.md) for the full list of what is and is not certified, and for which
definitions to read.

## License

Released under the MIT License. See [`LICENSE`](LICENSE).
