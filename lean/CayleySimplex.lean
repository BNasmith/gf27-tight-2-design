import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Lean certificate for "From GF(27) to a tight 2-design in the Cayley plane"

Lean 4.26.0 with Mathlib v4.26.0.  The file follows the paper, and the theorems carry the numbers of the paper.

## Notation

    paper                  this file
    Z, with Z³ = Z - 1     Z : GF27               x = a + bZ + cZ² is the triple ⟨a, b, c⟩
    ω^t for t ∈ GF(3)      χ t
    φ(L)                   φ x y                  L is the line through the distinct points x and y
    e_x                    e x                    V is the space of functions from GF27 to ℂ
    ⟨p, q, r⟩, ⟨p, q⟩        ⟪p, q, r⟫, ⟪p, q⟫
    tr(p), p ∘ q           tr p, p ⊙ q
    g_v, σ_s, τ_v          g v, σ s, τ v
    E_k(d), p, P_v         E k d, pt z, P z v     z is a cube root of z3 = (5 - 3√-3)/9126
    Herm(3, O)             HermO, with product jord M N = ½(MN + NM), trace trO, inner product ipO, determinant detO
    p ↦ (A, B)             Φ p = toO A B

## The results (at the end of the file)

* `theorem_A_4`      J, with the product defined by the trilinear form, is isomorphic to Herm(3, O).  The isomorphism
                     carries e₀ to the identity matrix and ⟨p, p, p⟩ to the octonionic determinant.
* `main_theorem`     There is a set of 27 hermitian 3 × 3 matrices M over the octonions, with M² = M and tr M = 1, whose
                     pairwise inner products are all 4/13, and it passes the test (4.2) for 2-designs.
* `tight_design`     The same for the explicit points P_v of Theorem 4.6, for each of the three cube roots z.
* `warm_up_theorem`  The same for the 39 points E_k(d) of Section 4.3, with inner products 0 and 1/3.

## Where each statement of the paper is proved

    Section 2     GF27 (a `Field`), card_GF27, Z_cubed, Sq_iff, card_squares, Sq_neg, cube_coordinates, orthogonality,
                  col (the exponent of the colour, defined with the square direction), col_comm and col_third (it does
                  not depend on the choice of points), colour_grid, col_zero, col_mul, col_neg, eq_2_1, trace_formula
    Section 3.1   form, form_swap, form_rot, form_basis, eq_3_1, g_preserves, σ_preserves
    Remark 3.1    τ_preserves
    Section 3.2   tr, ip, mul, eq_3_2, eq_3_3, automorphism, ip_assoc, ip_eq, ip_nondegenerate, e0_mul, eq_3_4,
                  ip_eq_tr_mul
    Section 3.3   J, form_real, mul_mem_J, eq_3_5, ip_pos, g_mem, σ_mem, g_mul, σ_mul
    Theorem 3.4   theorem_A_4
    Section 4.1   IsPoint, lemma_4_1, eq_4_1
    Section 4.2   Q₀, Q₁, Q₂, TwoDesignTest, lemma_4_2_one, lemma_4_2_two, annihilator_27, annihilator_39
    Section 4.3   lemma_4_3, lemma_4_4, E_inner, design39_test
    Section 4.4   equation_zero, equation_neg_one, prop_4_5, normSq_z, exists_z
    Section 4.5   theorem_4_6, g_on_P, σ_on_P
    Appendix A.1  Oct (the octonions), HermO, detO, lemma_A_1, freudenthal (the formulas (3.2) for Herm(3, O))
    Appendix A.2  q, br, RT_relations, W (with W_def), eq_A_1, W_GF3, W_neg, W_unitary, lemma_A_2, lemma_A_3
                  (with colour_in_plane)
    Appendix A.3  cubic_form (with W_transversal), det_Φ, Φ_mul, theorem_A_4

Some proofs are organised differently from those of the paper, but the statements are the same.

## What is NOT certified here

* That `Oct` is "the" algebra of octonions.  We prove that it is an 8-dimensional real algebra with identity,
  alternative, with a positive definite multiplicative norm; by Hurwitz' theorem there is only one.
* That the points of OP² are the hermitian idempotents of trace 1 over O.  We take this as the definition.
* Hoggar's theorem that a finite set of points of OP² is a 2-design exactly when it passes the test (4.2), and the
  definition of "tight" in terms of the annihilator polynomial.
* The statements about the literature, and the remark in Section 4 that the 39 points are not isometric to those
  of Cohn, Kumar and Minton.

## Trust

The proofs use no `sorry`, no `native_decide` and no extra axioms: `#print axioms` at the end of the file lists
only `propext`, `Classical.choice` and `Quot.sound`, the three standard axioms of Lean and Mathlib.  To trust
`main_theorem` it is enough to read the definitions it uses: `Oct` with its multiplication, conjugation and
identity, `MatO`, `trO`, `jord`, `ipO`, `IsCayleyPoint`, `Q₁`, `Q₂` and `TwoDesignTest`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open Finset Complex
open scoped ComplexConjugate

namespace CayleySimplex

/-! # Section 2. Coloured lines -/

/-- The element `a + bZ + cZ²` of GF(27) = GF(3)[Z], Z³ = Z - 1. -/
@[ext] structure GF27 where
  a : ZMod 3
  b : ZMod 3
  c : ZMod 3
deriving DecidableEq

namespace GF27

def equivProd : GF27 ≃ ZMod 3 × ZMod 3 × ZMod 3 where
  toFun x := (x.a, x.b, x.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype GF27 := Fintype.ofEquiv _ equivProd.symm

/-! Addition and multiplication in GF(3) = `ZMod 3`, unfolded so that the kernel computes quickly. -/
def ad (x y : ZMod 3) : ZMod 3 := (Fin.add x y : Fin 3)
def mu (x y : ZMod 3) : ZMod 3 := (Fin.mul x y : Fin 3)
def ne (x : ZMod 3) : ZMod 3 := (Fin.mul 2 x : Fin 3)
theorem ad_eq : ∀ x y, ad x y = x + y := by decide
theorem mu_eq : ∀ x y, mu x y = x * y := by decide
theorem ne_eq : ∀ x, ne x = -x := by decide

instance : Zero GF27 := ⟨⟨0, 0, 0⟩⟩
instance : One GF27 := ⟨⟨1, 0, 0⟩⟩
instance : Add GF27 := ⟨fun x y => ⟨ad x.a y.a, ad x.b y.b, ad x.c y.c⟩⟩
instance : Neg GF27 := ⟨fun x => ⟨ne x.a, ne x.b, ne x.c⟩⟩
instance : Sub GF27 := ⟨fun x y => ⟨ad x.a (ne y.a), ad x.b (ne y.b), ad x.c (ne y.c)⟩⟩
/-- Multiplication of polynomials in Z, with Z³ = Z - 1 and Z⁴ = Z² - Z (see `mul_a`, `mul_b`, `mul_c`). -/
instance : Mul GF27 := ⟨fun x y =>
  ⟨ad (mu x.a y.a) (ne (ad (mu x.b y.c) (mu x.c y.b))),
   ad (ad (ad (mu x.a y.b) (mu x.b y.a)) (ad (mu x.b y.c) (mu x.c y.b))) (ne (mu x.c y.c)),
   ad (ad (ad (mu x.a y.c) (mu x.b y.b)) (mu x.c y.a)) (mu x.c y.c)⟩⟩

@[simp] theorem zero_a : (0 : GF27).a = 0 := rfl
@[simp] theorem zero_b : (0 : GF27).b = 0 := rfl
@[simp] theorem zero_c : (0 : GF27).c = 0 := rfl
@[simp] theorem one_a : (1 : GF27).a = 1 := rfl
@[simp] theorem one_b : (1 : GF27).b = 0 := rfl
@[simp] theorem one_c : (1 : GF27).c = 0 := rfl
@[simp] theorem add_a (x y : GF27) : (x + y).a = x.a + y.a := ad_eq _ _
@[simp] theorem add_b (x y : GF27) : (x + y).b = x.b + y.b := ad_eq _ _
@[simp] theorem add_c (x y : GF27) : (x + y).c = x.c + y.c := ad_eq _ _
@[simp] theorem neg_a (x : GF27) : (-x).a = -x.a := ne_eq _
@[simp] theorem neg_b (x : GF27) : (-x).b = -x.b := ne_eq _
@[simp] theorem neg_c (x : GF27) : (-x).c = -x.c := ne_eq _
theorem mul_a (x y : GF27) : (x * y).a = x.a * y.a + -(x.b * y.c + x.c * y.b) := by
  simp only [← mu_eq, ← ad_eq, ← ne_eq]; rfl
theorem mul_b (x y : GF27) :
    (x * y).b = x.a * y.b + x.b * y.a + (x.b * y.c + x.c * y.b) + -(x.c * y.c) := by
  simp only [← mu_eq, ← ad_eq, ← ne_eq]; rfl
theorem mul_c (x y : GF27) : (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a + x.c * y.c := by
  simp only [← mu_eq, ← ad_eq]; rfl

@[simp] theorem sub_a (x y : GF27) : (x - y).a = x.a - y.a := by
  rw [sub_eq_add_neg (x.a), ← ne_eq, ← ad_eq]; rfl
@[simp] theorem sub_b (x y : GF27) : (x - y).b = x.b - y.b := by
  rw [sub_eq_add_neg (x.b), ← ne_eq, ← ad_eq]; rfl
@[simp] theorem sub_c (x y : GF27) : (x - y).c = x.c - y.c := by
  rw [sub_eq_add_neg (x.c), ← ne_eq, ← ad_eq]; rfl

instance : CommRing GF27 where
  sub := (· - ·)
  sub_eq_add_neg x y := by ext <;> simp [sub_a, sub_b, sub_c, sub_eq_add_neg]
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  neg_add_cancel x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp only [mul_a, mul_b, mul_c] <;> ring
  one_mul x := by ext <;> simp [mul_a, mul_b, mul_c]
  mul_one x := by ext <;> simp [mul_a, mul_b, mul_c]
  mul_comm x y := by ext <;> simp only [mul_a, mul_b, mul_c] <;> ring
  left_distrib x y z := by ext <;> simp only [mul_a, mul_b, mul_c, add_a, add_b, add_c] <;> ring
  right_distrib x y z := by ext <;> simp only [mul_a, mul_b, mul_c, add_a, add_b, add_c] <;> ring
  zero_mul x := by ext <;> simp [mul_a, mul_b, mul_c]
  mul_zero x := by ext <;> simp [mul_a, mul_b, mul_c]
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The inverse of x is x²⁵. -/
theorem mul_pow_25 : ∀ x : GF27, x ≠ 0 → x * x ^ 25 = 1 := by decide +kernel

instance : Field GF27 where
  inv x := x ^ 25
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := mul_pow_25
  inv_zero := by decide +kernel
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

end GF27

open GF27

/-- GF27 is a field with 27 elements, so it is the field GF(27). -/
theorem card_GF27 : Fintype.card GF27 = 27 := by decide +kernel

/-- The generator Z. -/
def Z : GF27 := ⟨0, 1, 0⟩
theorem Z_cubed : Z ^ 3 = Z - 1 := by decide +kernel
theorem coordinates : ∀ x : GF27, x = ⟨x.a, 0, 0⟩ + ⟨x.b, 0, 0⟩ * Z + ⟨x.c, 0, 0⟩ * Z ^ 2 := by
  decide +kernel

/-- `x` is a nonzero square. -/
def Sq (x : GF27) : Prop := x ^ 13 = 1
instance : DecidablePred Sq := fun x => inferInstanceAs (Decidable (x ^ 13 = 1))

theorem Sq_iff : ∀ x : GF27, Sq x ↔ x ≠ 0 ∧ ∃ y, x = y * y := by decide +kernel
theorem card_squares : (univ.filter Sq).card = 13 := by decide +kernel
theorem pow_13 : ∀ x : GF27, x ≠ 0 → x ^ 13 = if Sq x then 1 else -1 := by decide +kernel
/-- Each pair ±x with x ≠ 0 contains exactly one square. -/
theorem Sq_neg : ∀ x : GF27, x ≠ 0 → (Sq (-x) ↔ ¬ Sq x) := by decide +kernel
/-- Cubing: x³ = (a - b + c) + (b + c)Z + cZ². -/
theorem cube_coordinates : ∀ x : GF27, x ^ 3 = ⟨x.a - x.b + x.c, x.b + x.c, x.c⟩ := by decide +kernel

theorem three : (3 : GF27) = 0 := by decide +kernel

/-- The element of {d, -d} that is a square. -/
def sqDir (d : GF27) : GF27 := if Sq d then d else -d

/-- The exponent of the colour of the line through two distinct points x and y:
`b(x/d)`, where `d` is the direction of the line that is a square. -/
def col (x y : GF27) : ZMod 3 := (x / sqDir (y - x)).b

/-- The only facts about 12th powers that are checked element by element. -/
theorem sqDir_inv : ∀ d : GF27, (sqDir d) ^ 25 = d ^ 12 := by decide +kernel
theorem pow_13_cases : ∀ d : GF27, (d ^ 13).b = 0 := by decide +kernel
theorem cube_add (x y : GF27) : (x + y) ^ 3 = x ^ 3 + y ^ 3 := by
  linear_combination (x ^ 2 * y + x * y ^ 2) * three
theorem cube_sub (x y : GF27) : (x - y) ^ 3 = x ^ 3 - y ^ 3 := by
  linear_combination (-x ^ 2 * y + x * y ^ 2) * three

/-- Formula (2.1): b(x/d) = b(x d¹²), for either choice of the direction d. -/
theorem eq_2_1 (x y : GF27) : col x y = (x * (y - x) ^ 12).b := by
  have h : (sqDir (y - x))⁻¹ = (y - x) ^ 12 := sqDir_inv _
  unfold col; rw [div_eq_mul_inv, h]
theorem twelfth_power_neg (d : GF27) : (-d) ^ 12 = d ^ 12 := Even.neg_pow (by decide) d

/-- The colour does not depend on the order of the points, nor on the two chosen points of the line
{x, y, -x-y}. -/
theorem col_comm (x y : GF27) : col x y = col y x := by
  have h := pow_13_cases (y - x)
  have e : (y - x) ^ 13 = y * (x - y) ^ 12 - x * (y - x) ^ 12 := by
    rw [show x - y = -(y - x) by ring, twelfth_power_neg, ← sub_mul, ← pow_succ']
  rw [e, sub_b] at h
  rw [eq_2_1, eq_2_1]; linear_combination -h
theorem col_third (x y : GF27) : col x (-x - y) = col x y := by
  rw [eq_2_1, eq_2_1, show -x - y - x = -(y - x) - x * 3 by ring, three, mul_zero, sub_zero, twelfth_power_neg]
theorem col_zero (y : GF27) : col 0 y = 0 := by rw [eq_2_1]; simp
theorem col_zero' (x : GF27) : col x 0 = 0 := by rw [col_comm, col_zero]
theorem col_neg (x y : GF27) : col (-x) (-y) = - col x y := by
  rw [eq_2_1, eq_2_1, show -y - -x = -(y - x) by ring, twelfth_power_neg, neg_mul, neg_b]
theorem col_opposite (x : GF27) : col x (-x) = 0 := by
  have := col_third x 0
  rwa [sub_zero, col_zero'] at this
/-- The two points y ± d give the same line through y. -/
theorem col_sub (y d : GF27) : col y (y - d) = col y (y + d) := by
  rw [eq_2_1, eq_2_1, show y - d - y = -(y + d - y) by ring, twelfth_power_neg]
/-- The 13 lines through 0 have colour 1: see `col_zero`.  The nine lines of direction 1 are coloured
by the coordinate b. -/
theorem colour_grid (x : GF27) : col x (x + 1) = x.b := by rw [eq_2_1]; simp
/-- The formula for d¹² in the proof of Lemma A.2. -/
theorem twelfth_power_formula : ∀ d : GF27, d ^ 12 =
    ⟨d.a ^ 2 - d.b ^ 2 + d.c ^ 2 - d.a * d.c + d.b * d.c, -(d.c ^ 2 + d.a * d.b),
      d.b ^ 2 - d.c ^ 2 - d.a * d.c⟩ := by decide +kernel

/-- The trace Tr(x) = x + x³ + x⁹ from GF(27) to GF(3), and the coordinate b written with it: b(x) = -Tr(Zx). -/
def Tr (x : GF27) : GF27 := x + x ^ 3 + x ^ 9
theorem Tr_values : Tr 1 = 0 ∧ Tr Z = 0 ∧ Tr (Z ^ 2) = -1 := by decide +kernel
theorem b_eq_trace : ∀ x : GF27, -Tr (Z * x) = ⟨x.b, 0, 0⟩ := by decide +kernel
/-- The trace formula for the colour: the exponent of ω is -Tr(Zxd¹²). -/
theorem trace_formula (x y : GF27) : (⟨col x y, 0, 0⟩ : GF27) = -Tr (Z * (x * (y - x) ^ 12)) := by
  rw [eq_2_1, b_eq_trace]

/-- φ(sL) = φ(L) for every nonzero square s. -/
theorem col_mul (s x y : GF27) (hs : Sq s) : col (s * x) (s * y) = col x y := by
  have hs0 : s ≠ 0 := ((Sq_iff s).1 hs).1
  have h : sqDir (s * y - s * x) = s * sqDir (y - x) := by
    have e : Sq (s * (y - x)) ↔ Sq (y - x) := by
      unfold Sq at *; rw [mul_pow, hs, one_mul]
    unfold sqDir
    rw [← mul_sub]
    by_cases h1 : Sq (y - x)
    · rw [if_pos h1, if_pos (e.2 h1)]
    · rw [if_neg h1, if_neg (fun h => h1 (e.1 h)), mul_neg]
  unfold col
  rw [h, mul_div_mul_left _ _ hs0]

/-! ## The cube roots of unity -/

/-- ω = e^{2πi/3} = -1/2 + (√3/2)i. -/
noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

theorem ω_rel : ω ^ 2 + ω + 1 = 0 := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [ω, pow_two]; nlinarith
  · simp [ω, pow_two]; ring
theorem ω_cubed : ω ^ 3 = 1 := by linear_combination (ω - 1) * ω_rel
theorem ω_conj : conj ω = ω ^ 2 := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp [ω, pow_two]; nlinarith
  · simp [ω, pow_two]; ring
theorem ω_ne_one : ω ≠ 1 := by
  intro h; have := congrArg Complex.re h; norm_num [ω] at this

/-- ω^t for t ∈ GF(3). -/
noncomputable def χ (t : ZMod 3) : ℂ := ω ^ t.val

@[simp] theorem χ_zero : χ 0 = 1 := by simp [χ]
theorem χ_one : χ 1 = ω := by
  have : (1 : ZMod 3).val = 1 := rfl
  simp [χ, this]
theorem χ_two : χ 2 = ω ^ 2 := by
  have : (2 : ZMod 3).val = 2 := rfl
  simp [χ, this]
theorem χ_add (s t : ZMod 3) : χ (s + t) = χ s * χ t := by
  have h : (s + t).val = (s.val + t.val) % 3 := ZMod.val_add s t
  unfold χ
  rw [h, ← pow_add]
  conv_rhs => rw [← Nat.div_add_mod (s.val + t.val) 3, pow_add, pow_mul, ω_cubed, one_pow, one_mul]
theorem χ_conj (t : ZMod 3) : conj (χ t) = χ (-t) := by
  have h : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases h t with rfl | rfl | rfl
  · simp
  · rw [χ_one, ω_conj, show (-1 : ZMod 3) = 2 from rfl, χ_two]
  · rw [χ_two, map_pow, ω_conj, show (-2 : ZMod 3) = 1 from rfl, χ_one]
    linear_combination ω * ω_cubed
theorem χ_mul_neg (t : ZMod 3) : χ t * χ (-t) = 1 := by rw [← χ_add]; simp
theorem χ_cubed (t : ZMod 3) : χ t ^ 3 = 1 := by
  unfold χ; rw [← pow_mul, mul_comm, pow_mul, ω_cubed, one_pow]
theorem χ_ne_zero (t : ZMod 3) : χ t ≠ 0 := fun h => by
  have := χ_mul_neg t; rw [h, zero_mul] at this; exact zero_ne_one this

/-- Orthogonality: if w ≠ 0, then the sum of ω^{b(wx)} over all x is 0. -/
theorem orthogonality (w : GF27) : ∑ x : GF27, χ (w * x).b = if w = 0 then 27 else 0 := by
  split_ifs with h
  · subst h; simp [card_GF27]
  · obtain ⟨u, hu⟩ : ∃ u : GF27, (w * u).b = 1 := ⟨w⁻¹ * Z, by rw [mul_inv_cancel_left₀ h]; rfl⟩
    have h2 : ∑ x : GF27, χ (w * x).b = ω * ∑ x : GF27, χ (w * x).b := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft u)]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Equiv.coe_addLeft, mul_add, add_b]
      rw [hu, χ_add, χ_one]
    have h3 : (1 - ω) * ∑ x : GF27, χ (w * x).b = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd (by linear_combination -h4) ω_ne_one
    · exact h4

/-- The colour φ(L) of the line L through x and y. -/
noncomputable def φ (x y : GF27) : ℂ := χ (col x y)

/-! # Section 3. The trilinear form -/

/-- The complex vector space with basis e_x, x ∈ GF(27); a vector is its family of coefficients. -/
abbrev V := GF27 → ℂ

/-- The basis vector e_x. -/
def e (x : GF27) : V := fun y => if y = x then 1 else 0

/-- The values ⟨e_x, e_y, e_z⟩: 1 at a point, -½φ(L) on a line, and 0 otherwise. -/
noncomputable def t (x y z : GF27) : ℂ :=
  if x + y + z = 0 then (if x = y then 1 else -(1 / 2) * φ x y) else 0

/-- The symmetric trilinear form ⟨p, q, r⟩. -/
noncomputable def form (p q r : V) : ℂ := ∑ x, ∑ y, ∑ z, t x y z * p x * q y * r z

@[inherit_doc] notation:max "⟪" p ", " q ", " r "⟫" => form p q r

/-- Three points x, y, z with sum 0 are either equal or three distinct points of a line. -/
theorem point_or_line (x y : GF27) : (x = y → -x - y = x) ∧ (x ≠ y → -x - y ≠ x ∧ -x - y ≠ y) :=
  ⟨fun h => by rw [h]; linear_combination -y * three,
   fun h => ⟨fun h' => h (by linear_combination h' + x * three), fun h' => h (by linear_combination -h' - y * three)⟩⟩

theorem t_swap (x y z : GF27) : t y x z = t x y z := by
  unfold t φ
  rw [add_comm y x, col_comm y x]
  simp only [eq_comm (a := y) (b := x)]
theorem t_rot (x y z : GF27) : t x z y = t x y z := by
  unfold t φ
  rw [show x + z + y = x + y + z by ring]
  split_ifs with h h1 h2 h2
  · rfl
  · exact absurd ((by have := (point_or_line x y); by_contra hc
                      exact (this.2 hc).1 (by linear_combination -h - h1)) : x = y) h2
  · subst h2
    exact absurd (by have := (point_or_line x x).1 rfl; rw [← this]; linear_combination -h) h1
  · rw [show z = -x - y by linear_combination h, col_third x y]
  · rfl

theorem form_swap (p q r : V) : ⟪q, p, r⟫ = ⟪p, q, r⟫ := by
  unfold form
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [t_swap]; ring
theorem form_rot (p q r : V) : ⟪p, r, q⟫ = ⟪p, q, r⟫ := by
  unfold form
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [t_rot]; ring

theorem form_add (p q r r' : V) : ⟪p, q, r + r'⟫ = ⟪p, q, r⟫ + ⟪p, q, r'⟫ := by
  simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]
theorem form_smul (p q r : V) (c : ℂ) : ⟪p, q, c • r⟫ = c * ⟪p, q, r⟫ := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Expansion in the third argument. -/
theorem form_expand (p q r : V) : ⟪p, q, r⟫ = ∑ z, r z * ⟪p, q, e z⟫ := by
  have h : ∀ z, ⟪p, q, e z⟫ = ∑ x, ∑ y, t x y z * p x * q y := by
    intro z
    unfold form e
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp
  simp only [h, Finset.mul_sum]
  unfold form
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  ring

theorem form_basis (x y z : GF27) : ⟪e x, e y, e z⟫ = t x y z := by
  unfold form e
  simp

/-- The trilinear form as a double sum over x and y, with z = -x-y. -/
theorem form_double (p q r : V) :
    ⟪p, q, r⟫ = ∑ x, ∑ y, (if x = y then 1 else -(1 / 2) * φ x y) * p x * q y * r (-x - y) := by
  unfold form
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (-x - y)]
  · unfold t; rw [if_pos (by ring)]
  · intro z _ hz
    unfold t
    rw [if_neg (fun h => hz (by linear_combination h))]; ring
  · simp

/-- (3.1): ⟨p,p,p⟩ = Σ a_x³ - ½ Σ φ(L) a_x a_y a_z over ordered pairs x ≠ y, where z = -x-y.
Each line contains six ordered pairs, so this is Σ a_x³ - 3 Σ_L φ(L) a_x a_y a_z. -/
theorem eq_3_1 (p : V) : ⟪p, p, p⟫ =
    ∑ x, p x ^ 3 - (1 / 2) * ∑ x, ∑ y ∈ univ.filter (· ≠ x), φ x y * p x * p y * p (-x - y) := by
  rw [form_double, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), if_pos rfl, (point_or_line x x).1 rfl, sub_eq_add_neg]
  refine congrArg₂ (· + ·) (by ring) ?_
  · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    have : univ.erase x = univ.filter (· ≠ x) := by ext; simp
    rw [this]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [if_neg (fun h => (Finset.mem_filter.1 hy).2 h.symm)]; ring

theorem form_add₁ (p p' q r : V) : ⟪p + p', q, r⟫ = ⟪p, q, r⟫ + ⟪p', q, r⟫ := by
  simp only [form, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
theorem form_smul₁ (p q r : V) (c : ℂ) : ⟪c • p, q, r⟫ = c * ⟪p, q, r⟫ := by
  rw [← form_swap, ← form_rot, form_smul, form_rot, form_swap]
theorem form_add₂ (p q q' r : V) : ⟪p, q + q', r⟫ = ⟪p, q, r⟫ + ⟪p, q', r⟫ := by
  rw [← form_swap p (q + q'), form_add₁, form_swap p q, form_swap p q']
theorem form_smul₂ (p q r : V) (c : ℂ) : ⟪p, c • q, r⟫ = c * ⟪p, q, r⟫ := by
  rw [← form_swap, form_smul₁, form_swap]

/-! ## 3.1 Symmetries -/

/-- Characters: g_v(e_x) = ω^{b(vx)} e_x. -/
noncomputable def g (v : GF27) (p : V) : V := fun x => χ (v * x).b * p x
/-- Squares: σ_s(e_x) = e_{sx}. -/
noncomputable def σ (s : GF27) (p : V) : V := fun x => p (x / s)
/-- Translations: τ_v(e_x) = ω^{b(v x¹²)} e_{x+v}. -/
noncomputable def τ (v : GF27) (p : V) : V := fun x => χ (v * (x - v) ^ 12).b * p (x - v)

theorem g_basis (v x : GF27) : g v (e x) = χ (v * x).b • e x := by
  funext y; by_cases h : y = x
  · subst h; simp [g, e]
  · simp [g, e, h]
theorem σ_basis (s x : GF27) (hs : s ≠ 0) : σ s (e x) = e (s * x) := by
  funext y
  have : y / s = x ↔ y = s * x := by rw [div_eq_iff hs, mul_comm]
  simp [σ, e, this]
theorem τ_basis (v x : GF27) : τ v (e x) = χ (v * x ^ 12).b • e (x + v) := by
  funext y
  by_cases h : y = x + v
  · subst h; simp [τ, e]
  · have : y - v ≠ x := fun h' => h (by rw [← h']; ring)
    simp [τ, e, h, this]

theorem g_preserves (v : GF27) (p q r : V) : ⟪g v p, g v q, g v r⟫ = ⟪p, q, r⟫ := by
  simp only [form_double]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have h : χ (v * x).b * χ (v * y).b * χ (v * (-x - y)).b = 1 := by
    rw [← χ_add, ← χ_add, ← add_b, ← add_b, show v * x + v * y + v * (-x - y) = 0 by ring]; simp
  simp only [g]
  linear_combination ((if x = y then 1 else -(1 / 2) * φ x y) * p x * q y * r (-x - y)) * h

theorem σ_preserves (s : GF27) (hs : Sq s) (p q r : V) : ⟪σ s p, σ s q, σ s r⟫ = ⟪p, q, r⟫ := by
  have hs0 : s ≠ 0 := ((Sq_iff s).1 hs).1
  simp only [form_double]
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ s hs0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ s hs0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have m : ∀ x, (Equiv.mulLeft₀ s hs0) x = s * x := fun _ => rfl
  simp only [m, σ, φ, col_mul s x y hs, mul_right_inj' hs0]
  rw [mul_div_cancel_left₀ _ hs0, mul_div_cancel_left₀ _ hs0,
    show (-(s * x) - s * y) / s = -x - y by field_simp]

/-- The colour of a translated line, with the three scalars that compensate for the change. -/
theorem neg_cube (x : GF27) : (-x) ^ 3 = -x ^ 3 := by ring
theorem twelfth_sum (x y : GF27) : (y - x) ^ 12 + x ^ 12 + y ^ 12 + (-x - y) ^ 12 = 0 := by
  have h : ∀ d : GF27, d ^ 12 = d ^ 3 * (d ^ 3) ^ 3 := fun d => by ring
  rw [h (y - x), h x, h y, h (-x - y), show -x - y = -(x + y) by ring, neg_cube, cube_add, cube_sub]
  rw [neg_cube, cube_add, cube_sub]
  linear_combination (x ^ 3 * (x ^ 3) ^ 3 + y ^ 3 * (y ^ 3) ^ 3) * three
theorem τ_aux (v x y : GF27) :
    col (x + v) (y + v) + (v * x ^ 12).b + (v * y ^ 12).b + (v * (-x - y) ^ 12).b = col x y := by
  rw [eq_2_1, eq_2_1, show y + v - (x + v) = y - x by ring]
  simp only [← add_b]
  exact congrArg GF27.b (by linear_combination v * twelfth_sum x y)
theorem τ_aux' (x : GF27) : x ^ 12 + x ^ 12 + (-x - x) ^ 12 = 0 := by
  have := twelfth_sum x x; rwa [sub_self, zero_pow (by norm_num), zero_add] at this

theorem τ_preserves (v : GF27) (p q r : V) : ⟪τ v p, τ v q, τ v r⟫ = ⟪p, q, r⟫ := by
  simp only [form_double]
  rw [← Equiv.sum_comp (Equiv.addRight v)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight v)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h3 : ∀ v : GF27, -v - v - v = 0 := fun v => by linear_combination -v * three
  have e1 : -(x + v) - (y + v) - v = -x - y := by linear_combination h3 v
  simp only [Equiv.coe_addRight, τ, add_sub_cancel_right, e1, add_left_inj, φ]
  split_ifs with h
  · subst h
    have : χ (v * x ^ 12).b * χ (v * x ^ 12).b * χ (v * (-x - x) ^ 12).b = 1 := by
      rw [← χ_add, ← χ_add, ← add_b, ← add_b, ← mul_add, ← mul_add, τ_aux' x]; simp
    linear_combination (p x * q x * r (-x - x)) * this
  · have := congrArg χ (τ_aux v x y)
    simp only [χ_add] at this
    linear_combination (-(1 / 2) * p x * q y * r (-x - y)) * this

/-! ## 3.2 Choosing an identity

The translations τ_v permute the 27 lines ℂe_x transitively and preserve the form, so no basis vector is special.
We choose e₀ as the identity. -/

/-- The trace tr(p), the first line of (3.2). -/
noncomputable def tr (p : V) : ℂ := 3 * ⟪p, e 0, e 0⟫
/-- The inner product ⟨p, q⟩, the second line of (3.2). -/
noncomputable def ip (p q : V) : ℂ := tr p * tr q - 6 * ⟪p, q, e 0⟫
@[inherit_doc] notation:max "⟪" p ", " q "⟫" => ip p q
/-- The right side of the last line of (3.2). -/
noncomputable def rhs (p q r : V) : ℂ :=
  3 * ⟪p, q, r⟫ + (1 / 2) * (tr p * ⟪q, r⟫ + tr q * ⟪p, r⟫ + tr r * ⟪p, q⟫ - tr p * tr q * tr r)

/-- The product p ∘ q, defined by (3.2): the coefficient at w is found from ⟨p ∘ q, e_{-w}⟩. -/
noncomputable def mul (p q : V) : V := fun w => (1 / 3) * rhs p q (e (-w))

@[inherit_doc] infixl:75 " ⊙ " => mul

/-- tr(p) is 3 times the coefficient of e₀. -/
theorem tr_eq (p : V) : tr p = 3 * p 0 := by
  unfold tr
  rw [form_double, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp [e]
  · intro y _ hy; simp [e, hy]
  · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hy : y = 0
    · subst hy; simp [e, hx]
    · simp [e, hy]
  · simp

theorem ip_eq (p q : V) : ⟪p, q⟫ = 3 * ∑ x, p x * q (-x) := by
  have h : ⟪p, q, e 0⟫ = ∑ x, (if x = 0 then 1 else -(1 / 2)) * p x * q (-x) := by
    rw [form_double]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (-x)]
    · have h2 : ∀ x : GF27, (x = -x ↔ x = 0) ∧ col x (-x) = 0 := fun x =>
        ⟨⟨fun h => by linear_combination x * three - h, fun h => by rw [h, neg_zero]⟩, col_opposite x⟩
      simp only [(h2 x).1, φ, (h2 x).2, χ_zero, mul_one, show -x - -x = 0 by ring, e, if_true]
    · intro y _ hy
      have : -x - y ≠ 0 := fun h => hy (by linear_combination -h)
      simp [e, this]
    · simp
  have h2 : ∑ x, (if x = 0 then (1 : ℂ) else -(1 / 2)) * p x * q (-x)
      = (3 / 2) * (p 0 * q 0) - (1 / 2) * ∑ x, p x * q (-x) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : GF27)),
      ← Finset.add_sum_erase _ (fun x => p x * q (-x)) (Finset.mem_univ (0 : GF27)), mul_add, Finset.mul_sum]
    have : ∑ x ∈ univ.erase (0 : GF27), (if x = 0 then (1 : ℂ) else -(1 / 2)) * p x * q (-x)
        = -∑ x ∈ univ.erase (0 : GF27), (1 / 2) * (p x * q (-x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [if_neg (Finset.ne_of_mem_erase hx)]; ring
    rw [this]; simp; ring
  unfold ip
  rw [h, h2, tr_eq, tr_eq]; ring

theorem tr_expand (r : V) : tr r = ∑ z, r z * tr (e z) := by
  simp [tr_eq, e]; ring
theorem ip_expand (p r : V) : ⟪p, r⟫ = ∑ z, r z * ⟪p, e z⟫ := by
  unfold ip
  rw [form_rot, form_expand, tr_expand r, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [form_rot p (e z) (e 0)]; ring
theorem ip_symm (p q : V) : ⟪q, p⟫ = ⟪p, q⟫ := by unfold ip; rw [form_swap]; ring
theorem rhs_expand (p q r : V) : rhs p q r = ∑ z, r z * rhs p q (e z) := by
  unfold rhs
  rw [form_expand p q r, ip_expand q r, ip_expand p r, tr_expand r]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  ring

/-- (3.2): the product satisfies its defining equation for all r. -/
theorem eq_3_2 (p q r : V) : ⟪p ⊙ q, r⟫ =
    3 * ⟪p, q, r⟫ + (1 / 2) * (tr p * ⟪q, r⟫ + tr q * ⟪p, r⟫ + tr r * ⟪p, q⟫ - tr p * tr q * tr r) := by
  show _ = rhs p q r
  rw [ip_eq, rhs_expand, Finset.mul_sum, ← Equiv.sum_comp (Equiv.neg GF27)]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mul, Equiv.neg_apply, neg_neg]; ring

theorem ip_single (p : V) (x : GF27) : ⟪p, e x⟫ = 3 * p (-x) := by
  rw [ip_eq, Finset.sum_eq_single (-x)]
  · simp [e]
  · intro y _ hy
    have : -y ≠ x := fun h => hy (by rw [← h]; ring)
    simp [e, this]
  · simp
/-- The inner product is nondegenerate, so (3.2) determines the product. -/
theorem ip_nondegenerate (p : V) (h : ∀ r, ⟪p, r⟫ = 0) : p = 0 := by
  funext x
  have := h (e (-x))
  rw [ip_single, neg_neg] at this
  simpa using this

theorem ip_add (p q r : V) : ⟪p + q, r⟫ = ⟪p, r⟫ + ⟪q, r⟫ := by
  simp only [ip_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
theorem ip_smul (p r : V) (c : ℂ) : ⟪c • p, r⟫ = c * ⟪p, r⟫ := by
  simp only [ip_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by ring
theorem ip_sub (p q r : V) : ⟪p - q, r⟫ = ⟪p, r⟫ - ⟪q, r⟫ := by
  simp only [ip_eq, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; ring
theorem ext_ip {p q : V} (h : ∀ r, ⟪p, r⟫ = ⟪q, r⟫) : p = q :=
  sub_eq_zero.1 (ip_nondegenerate _ fun r => by rw [ip_sub, h r, sub_self])

theorem mul_comm' (p q : V) : p ⊙ q = q ⊙ p :=
  ext_ip fun r => by rw [eq_3_2, eq_3_2, form_swap, ip_symm q p]; ring
theorem tr_e0 : tr (e 0) = 3 := by rw [tr_eq]; simp [e]
/-- e₀ is the identity. -/
theorem e0_mul (p : V) : e 0 ⊙ p = p := ext_ip fun r => by
  rw [eq_3_2, tr_e0, show ⟪e 0, p, r⟫ = ⟪p, r, e 0⟫ by rw [form_swap, form_rot]]
  have h : ∀ q, ⟪e 0, q⟫ = tr q := fun q => by rw [ip_eq, tr_eq, Finset.sum_eq_single 0] <;> simp +contextual [e]
  rw [h, h]; unfold ip; ring
/-- ⟨p, q⟩ = tr(p ∘ q). -/
theorem ip_eq_tr_mul (p q : V) : ⟪p, q⟫ = tr (p ⊙ q) := by
  have h : ∀ q, ⟪q, e 0⟫ = tr q := fun q => by rw [ip_single, tr_eq]; simp
  rw [← h, eq_3_2, h, h, tr_e0]; unfold ip; ring

/-- (3.3): the inner product and the product, written with the trilinear form alone. -/
theorem eq_3_3 (p q r : V) :
    ⟪p, q⟫ = 9 * ⟪p, e 0, e 0⟫ * ⟪q, e 0, e 0⟫ - 6 * ⟪p, q, e 0⟫ ∧
    ⟪p ⊙ q, r⟫ = 3 * ⟪p, q, r⟫ + 27 * ⟪p, e 0, e 0⟫ * ⟪q, e 0, e 0⟫ * ⟪r, e 0, e 0⟫
      - 9 * (⟪p, e 0, e 0⟫ * ⟪q, r, e 0⟫ + ⟪q, e 0, e 0⟫ * ⟪p, r, e 0⟫
        + ⟪r, e 0, e 0⟫ * ⟪p, q, e 0⟫) := by
  constructor
  · unfold ip tr; ring
  · rw [eq_3_2]; unfold ip tr; ring
/-- The inner product is associative: ⟨p ∘ q, r⟩ = ⟨p, q ∘ r⟩. -/
theorem ip_assoc (p q r : V) : ⟪p ⊙ q, r⟫ = ⟪p, q ⊙ r⟫ := by
  rw [ip_symm (q ⊙ r) p, eq_3_2, eq_3_2, show ⟪q, r, p⟫ = ⟪p, q, r⟫ by rw [← form_rot, form_swap, form_rot, form_swap],
    ip_symm p q, ip_symm p r]
  ring

/-- A map of V onto V that preserves the form and fixes e₀ is an automorphism of the algebra. -/
theorem automorphism (f : V → V) (hf : ∀ p q r, ⟪f p, f q, f r⟫ = ⟪p, q, r⟫) (h0 : f (e 0) = e 0)
    (hs : Function.Surjective f) (p q : V) : f (p ⊙ q) = f p ⊙ f q := by
  have ht : ∀ p, tr (f p) = tr p := fun p => by
    have := hf p (e 0) (e 0)
    rw [h0] at this; unfold tr; rw [this]
  have hip : ∀ p q, ⟪f p, f q⟫ = ⟪p, q⟫ := fun p q => by
    have := hf p q (e 0)
    rw [h0] at this; unfold ip; rw [this, ht, ht]
  refine ext_ip fun r => ?_
  obtain ⟨r, rfl⟩ := hs r
  rw [hip, eq_3_2, eq_3_2, hf]; simp only [hip, ht]

theorem mul_add_right (p q r : V) : p ⊙ (q + r) = p ⊙ q + p ⊙ r := ext_ip fun s => by
  have h : ∀ q r, tr (q + r) = tr q + tr r := fun q r => by simp only [tr_eq, Pi.add_apply]; ring
  rw [ip_add, eq_3_2, eq_3_2, eq_3_2, h, ip_add, ip_symm (q + r) p, ip_add, ip_symm p q, ip_symm p r, form_add₂]
  ring
theorem mul_smul_right (p q : V) (c : ℂ) : p ⊙ (c • q) = c • p ⊙ q := ext_ip fun s => by
  have h : tr (c • q) = c * tr q := by simp only [tr_eq, Pi.smul_apply, smul_eq_mul]; ring
  rw [ip_smul, eq_3_2, eq_3_2, h, ip_smul, ip_symm (c • q) p, ip_smul, ip_symm p q, form_smul₂]
  ring
theorem mul_add_left (p q r : V) : (p + q) ⊙ r = p ⊙ r + q ⊙ r := by
  rw [mul_comm', mul_add_right, mul_comm' r, mul_comm' r]
theorem mul_smul_left (p q : V) (c : ℂ) : (c • p) ⊙ q = c • p ⊙ q := by
  rw [mul_comm', mul_smul_right, mul_comm' q]

/-- (3.4): the structure constants. -/
theorem eq_3_4 (x y : GF27) (hx : x ≠ 0) (hy : y ≠ 0) : e x ⊙ e y =
    if x = y then e (-x) else if x = -y then e 0 else (-(1 / 2) * φ x y) • e (x + y) := by
  have t0 : ∀ x : GF27, x ≠ 0 → tr (e x) = 0 := fun x hx => by rw [tr_eq]; simp [e, Ne.symm hx]
  funext w
  have hip : ⟪e x, e y⟫ = if x = -y then 3 else 0 := by
    rw [ip_single]
    by_cases h : x = -y
    · simp [e, h]
    · simp [e, h, Ne.symm h]
  simp only [mul, rhs, t0 x hx, t0 y hy, form_basis, hip]
  have hw : tr (e (-w)) = if w = 0 then 3 else 0 := by
    rw [tr_eq]
    by_cases h : w = 0
    · simp [e, h]
    · simp [e, h, eq_comm]
  rw [hw]
  unfold t
  have c1 : (x + y + -w = 0) ↔ w = x + y :=
    ⟨fun h => by linear_combination -h, fun h => by rw [h]; ring⟩
  have c2 : ∀ x : GF27, x + x = -x := by decide +kernel
  have c3 : ∀ y : GF27, y ≠ 0 → -y ≠ y := by decide +kernel
  have c4 : ∀ y : GF27, col (-y) y = 0 := fun y => by rw [col_comm, col_opposite]
  simp only [c1]
  by_cases h1 : x = y
  · subst h1
    have h2 : x ≠ -x := fun h => c3 x hx h.symm
    rw [if_pos rfl, if_pos rfl, if_neg h2, c2]
    by_cases h3 : w = -x
    · simp [e, h3]
    · simp [e, h3]
  · rw [if_neg h1, if_neg h1]
    by_cases h2 : x = -y
    · subst h2
      simp only [neg_add_cancel, if_true, φ, c4, χ_zero]
      by_cases h3 : w = 0
      · simp [e, h3]; norm_num
      · simp [e, h3]
    · rw [if_neg h2, if_neg h2]
      by_cases h3 : w = x + y
      · simp [e, h3]
      · simp [e, h3]

/-! ## 3.3 The real form -/

/-- J = {p : a_{-x} is the complex conjugate of a_x}, a real vector space. -/
def J : Submodule ℝ V where
  carrier := {p | ∀ x, p (-x) = conj (p x)}
  add_mem' := fun hp hq x => by simp [hp x, hq x]
  zero_mem' := fun x => by simp
  smul_mem' := fun c p hp x => by simp [hp x]

theorem mem_J {p : V} : p ∈ J ↔ ∀ x, p (-x) = conj (p x) := Iff.rfl
theorem e0_mem : e 0 ∈ J := fun x => by
  by_cases h : x = 0
  · subst h; simp [e]
  · simp [e, h]

@[simp] theorem conj_two : conj (2 : ℂ) = 2 := map_ofNat _ 2
@[simp] theorem conj_three : conj (3 : ℂ) = 3 := map_ofNat _ 3
@[simp] theorem conj_six : conj (6 : ℂ) = 6 := map_ofNat _ 6
theorem conj_half : conj (1 / 2 : ℂ) = 1 / 2 := by rw [map_div₀, map_one, map_ofNat]
/-- The trilinear form is real on J. -/
theorem form_real {p q r : V} (hp : p ∈ J) (hq : q ∈ J) (hr : r ∈ J) : conj ⟪p, q, r⟫ = ⟪p, q, r⟫ := by
  rw [form_double, map_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.neg GF27)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.neg GF27)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.neg_apply, map_mul, ← hp x, ← hq y, ← hr (-x - y), neg_inj,
    show -(-x - y) = -(-x) - -y by ring, φ, col_neg]
  have h : conj (if x = y then 1 else -(1 / 2) * χ (col x y)) = if x = y then 1 else -(1 / 2) * χ (-col x y) := by
    split_ifs
    · exact map_one _
    · rw [map_mul, χ_conj, map_neg, conj_half]
  rw [h]
theorem tr_real {p : V} (hp : p ∈ J) : conj (tr p) = tr p := by
  unfold tr; rw [map_mul, form_real hp e0_mem e0_mem, conj_three]
theorem ip_real {p q : V} (hp : p ∈ J) (hq : q ∈ J) : conj ⟪p, q⟫ = ⟪p, q⟫ := by
  unfold ip; simp only [map_mul, map_sub, tr_real hp, tr_real hq, form_real hp hq e0_mem, conj_six]

/-- (3.5): ⟨p, q⟩ = 3 Σ a_x conj(b_x) on J. -/
theorem eq_3_5 (p : V) {q : V} (hq : q ∈ J) : ⟪p, q⟫ = 3 * ∑ x, p x * conj (q x) := by
  rw [ip_eq]; simp only [mem_J.1 hq]
theorem ip_self {p : V} (hp : p ∈ J) : ⟪p, p⟫ = ((3 * ∑ x, normSq (p x) : ℝ) : ℂ) := by
  rw [eq_3_5 p hp]; simp only [Complex.mul_conj]; push_cast; rfl
/-- The inner product is positive definite on J. -/
theorem ip_pos {p : V} (hp : p ∈ J) (h : p ≠ 0) : 0 < (⟪p, p⟫).re := by
  rw [ip_self hp, Complex.ofReal_re]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  have : 0 < ∑ x, normSq (p x) :=
    Finset.sum_pos' (fun x _ => normSq_nonneg _) ⟨x, Finset.mem_univ _, normSq_pos.2 hx⟩
  linarith

theorem g_mem (v : GF27) {p : V} (hp : p ∈ J) : g v p ∈ J := fun x => by
  simp only [g, map_mul, hp x, χ_conj, mul_neg, neg_b]
theorem σ_mem (s : GF27) {p : V} (hp : p ∈ J) : σ s p ∈ J := fun x => by
  simp only [σ, neg_div, hp (x / s)]

theorem g_e0 (v : GF27) : g v (e 0) = e 0 := by rw [g_basis]; simp
theorem σ_e0 (s : GF27) (hs : Sq s) : σ s (e 0) = e 0 := by
  rw [σ_basis s 0 ((Sq_iff s).1 hs).1, mul_zero]
theorem g_tr (v : GF27) (p : V) : tr (g v p) = tr p := by
  unfold tr; conv_lhs => rw [← g_e0 v]
  rw [g_preserves]
theorem g_ip (v : GF27) (p q : V) : ⟪g v p, g v q⟫ = ⟪p, q⟫ := by
  unfold ip; rw [g_tr, g_tr]; conv_lhs => rw [← g_e0 v]
  rw [g_preserves]
theorem σ_tr (s : GF27) (hs : Sq s) (p : V) : tr (σ s p) = tr p := by
  unfold tr; conv_lhs => rw [← σ_e0 s hs]
  rw [σ_preserves s hs]
theorem σ_ip (s : GF27) (hs : Sq s) (p q : V) : ⟪σ s p, σ s q⟫ = ⟪p, q⟫ := by
  unfold ip; rw [σ_tr s hs, σ_tr s hs]; conv_lhs => rw [← σ_e0 s hs]
  rw [σ_preserves s hs]
theorem g_g (u v : GF27) (p : V) : g u (g v p) = g (u + v) p := by
  funext x; simp only [g]; rw [add_mul, add_b, χ_add]; ring
theorem g_zero (p : V) : g 0 p = p := by funext x; simp [g]
/-- g_v is an automorphism of the algebra. -/
theorem g_mul (v : GF27) (p q : V) : g v (p ⊙ q) = g v p ⊙ g v q :=
  automorphism _ (g_preserves v) (g_e0 v) (fun r => ⟨g (-v) r, by rw [g_g]; simp [g_zero]⟩) p q
/-- σ_s is an automorphism of the algebra. -/
theorem σ_mul (s : GF27) (hs : Sq s) (p q : V) : σ s (p ⊙ q) = σ s p ⊙ σ s q :=
  automorphism _ (σ_preserves s hs) (σ_e0 s hs) (fun r => ⟨fun x => r (s * x), by
    funext x; simp only [σ]; rw [mul_div_cancel₀ _ ((Sq_iff s).1 hs).1]⟩) p q

/-- The element with coefficients conj(a_{-x}); J is the set of p with st p = p. -/
noncomputable def st (p : V) : V := fun x => conj (p (-x))
theorem st_eq {p : V} (hp : p ∈ J) : st p = p := by
  funext x; simp only [st, hp x, Complex.conj_conj]
theorem mem_of_st {p : V} (h : st p = p) : p ∈ J := fun x => by
  conv_rhs => rw [← h]
  simp [st]
theorem form_conj (p q r : V) : conj ⟪p, q, r⟫ = ⟪st p, st q, st r⟫ := by
  rw [form_double, form_double, map_sum, ← Equiv.sum_comp (Equiv.neg GF27)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_sum, ← Equiv.sum_comp (Equiv.neg GF27)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Equiv.neg_apply, map_mul, st, neg_inj, show -(-x - y) = -(-x) - -y by ring, φ, col_neg]
  have h : conj (if x = y then 1 else -(1 / 2) * χ (-col x y)) = if x = y then 1 else -(1 / 2) * χ (col x y) := by
    split_ifs
    · exact map_one _
    · rw [map_mul, χ_conj, map_neg, conj_half, neg_neg]
  rw [h]
theorem st_e (w : GF27) : st (e w) = e (-w) := by
  funext x
  simp only [st, e, neg_eq_iff_eq_neg]; split_ifs <;> simp
/-- J is closed under the product, so it is a real algebra. -/
theorem mul_mem_J {p q : V} (hp : p ∈ J) (hq : q ∈ J) : p ⊙ q ∈ J := fun x => by
  have e0s : st (e 0) = e 0 := st_eq e0_mem
  have ht : ∀ r, conj (tr r) = tr (st r) := fun r => by
    unfold tr; rw [map_mul, conj_three, form_conj, e0s]
  have hip : ∀ r s, conj ⟪r, s⟫ = ⟪st r, st s⟫ := fun r s => by
    unfold ip; rw [map_sub, map_mul, map_mul, conj_six, ht, ht, form_conj, e0s]
  simp only [mul, rhs, map_mul, map_add, map_sub, hip, ht, form_conj, st_eq hp, st_eq hq, st_e, conj_three,
    conj_two, map_div₀, map_one]

/-! # Section 4. Points and 2-designs -/

/-! ## 4.1 Constructing Cayley plane points -/

/-- A point of OP², seen in J: an idempotent of trace 1. -/
def IsPoint (p : V) : Prop := p ∈ J ∧ p ⊙ p = p ∧ tr p = 1

/-- LEMMA 4.1.  An element of J of trace 1 is a point if and only if ⟨p, p, q⟩ = 0 for all q. -/
theorem lemma_4_1 (p : V) (hp : p ∈ J) (h1 : tr p = 1) : IsPoint p ↔ ∀ q, ⟪p, p, q⟫ = 0 := by
  have key : ∀ q, ⟪p ⊙ p - p, q⟫ = 3 * ⟪p, p, q⟫ + (1 / 2) * tr q * (⟪p, p⟫ - 1) := fun q => by
    rw [ip_sub, eq_3_2, h1]; ring
  constructor
  · rintro ⟨_, h, _⟩ q
    have hip : ⟪p, p⟫ = 1 := by rw [ip_eq_tr_mul, h, h1]
    have := key q
    rw [h, sub_self, hip] at this
    have h0 : ip 0 q = 0 := by rw [ip_eq]; simp
    rw [h0] at this; linear_combination (-1 / 3) * this
  · intro h
    refine ⟨hp, ?_, h1⟩
    have hip : ⟪p, p⟫ = 1 := by unfold ip; rw [h1, h]; ring
    refine sub_eq_zero.1 (ip_nondegenerate _ fun q => ?_)
    rw [key, h, hip]; ring

/-- The 13 lines through y are {y, y+d, y-d}, one for each nonzero square d. -/
theorem form_at_basis (p : V) (y : GF27) : ⟪p, p, e y⟫ =
    p y ^ 2 - ∑ d ∈ univ.filter Sq, φ y (y + d) * p (y + d) * p (y - d) := by
  have h0 : ⟪p, p, e y⟫ = ∑ d : GF27, (if d = 0 then 1 else -(1 / 2) * φ y (y + d)) * p (y + d) * p (y - d) := by
    rw [← form_rot, form_swap, form_double, Finset.sum_eq_single y]
    · rw [← Equiv.sum_comp (Equiv.addLeft y)]
      refine Finset.sum_congr rfl fun d _ => ?_
      have h3 : ∀ y : GF27, -y - y = y := fun y => by linear_combination -y * three
      have : -y - (y + d) = y - d := by linear_combination h3 y
      simp only [Equiv.coe_addLeft, this, e, left_eq_add, if_true]; ring
    · intro x _ hx; simp [e, hx]
    · simp
  rw [h0, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : GF27))]
  have hs : univ.erase (0 : GF27) = univ.filter Sq ∪ (univ.filter Sq).map (Equiv.neg GF27).toEmbedding := by
    decide +kernel
  have hd : Disjoint (univ.filter Sq) ((univ.filter Sq).map (Equiv.neg GF27).toEmbedding) := by decide +kernel
  have hz : ∀ d : GF27, Sq d → d ≠ 0 ∧ -d ≠ 0 := by decide +kernel
  rw [hs, Finset.sum_union hd, Finset.sum_map, ← Finset.sum_add_distrib, sub_eq_add_neg (p y ^ 2),
    ← Finset.sum_neg_distrib]
  congr 1
  · simp; ring
  · refine Finset.sum_congr rfl fun d hd => ?_
    have := hz d (Finset.mem_filter.1 hd).2
    simp only [Equiv.coe_toEmbedding, Equiv.neg_apply, if_neg this.1, if_neg this.2, φ, sub_neg_eq_add,
      ← sub_eq_add_neg y d, col_sub]
    ring

/-- (4.1): a trace-1 element p = Σ a_x e_x of J is a point exactly when a_y² = Σ φ(L) a_x a_{x'}, summed
over the 13 lines L = {y, x, x'} through y, for every y. -/
theorem eq_4_1 (p : V) (hp : p ∈ J) (h1 : tr p = 1) : IsPoint p ↔
    ∀ y, p y ^ 2 = ∑ d ∈ univ.filter Sq, φ y (y + d) * p (y + d) * p (y - d) := by
  rw [lemma_4_1 p hp h1]
  constructor
  · intro h y; have := h (e y); rw [form_at_basis] at this; exact sub_eq_zero.1 this
  · intro h q
    rw [form_expand]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [form_at_basis, h y]; ring

/-! ## 4.2 Testing for 2-designs -/

/-- The renormalised Jacobi polynomials of OP² of degree at most 2. -/
def Q₀ (_ : ℂ) : ℂ := 1
def Q₁ (α : ℂ) : ℂ := 13 * (3 * α - 1)
def Q₂ (α : ℂ) : ℂ := 9 * (91 * α ^ 2 - 65 * α + 10)

/-- The test (4.2) for t = 2: the sums of Q₁ and of Q₂ over all inner products of the points of X are 0.
Here f is the inner product.  That a finite set of points of OP² is a 2-design exactly when it passes
this test is due to Hoggar, and is not proved in this file. -/
def TwoDesignTest {α : Type*} (f : α → α → ℂ) (X : Finset α) : Prop :=
  ∑ p ∈ X, ∑ q ∈ X, Q₁ (f p q) = 0 ∧ ∑ p ∈ X, ∑ q ∈ X, Q₂ (f p q) = 0

/-- LEMMA 4.2 (1).  Let X be a set of 39 points that is divided into triples, where `triple p` is the name of the
triple of p.  If the inner product is 0 for two points of one triple, and 1/3 for points of different triples,
then X passes the test for 2-designs. -/
theorem lemma_4_2_one {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → α → ℂ) (X : Finset α) (triple : α → β)
    (card : X.card = 39) (three : ∀ p ∈ X, (X.filter fun q => triple q = triple p).card = 3)
    (inner : ∀ p ∈ X, ∀ q ∈ X, f p q = if p = q then 1 else if triple q = triple p then 0 else 1 / 3) :
    TwoDesignTest f X := by
  -- each point has inner product 1 with itself, 0 with 2 points, and 1/3 with the other 36
  have key : ∀ Q : ℂ → ℂ, Q 1 + 2 * Q 0 + 36 * Q (1 / 3) = 0 → ∀ p ∈ X, ∑ q ∈ X, Q (f p q) = 0 := by
    intro Q hQ p hp
    have h3 := three p hp
    have hrest : (X.filter fun q => ¬ triple q = triple p).card = 36 := by
      have := Finset.filter_card_add_filter_neg_card_eq_card (s := X) (fun q => triple q = triple p); omega
    have hp' : p ∈ X.filter fun q => triple q = triple p := Finset.mem_filter.2 ⟨hp, rfl⟩
    have htwo : ((X.filter fun q => triple q = triple p).erase p).card = 2 := by
      rw [Finset.card_erase_of_mem hp', h3]
    rw [← Finset.sum_filter_add_sum_filter_not X (fun q => triple q = triple p), ← Finset.add_sum_erase _ _ hp',
      Finset.sum_congr rfl (g := fun _ => Q 0), Finset.sum_congr (s₁ := X.filter fun q => ¬ _) rfl (g := fun _ => Q (1 / 3)),
      Finset.sum_const, Finset.sum_const, htwo, hrest, inner p hp p hp, if_pos rfl]
    · simp only [nsmul_eq_mul]; push_cast; linear_combination hQ
    · intro q hq
      obtain ⟨hq, h⟩ := Finset.mem_filter.1 hq
      rw [inner p hp q hq, if_neg (fun e => h (by rw [e])), if_neg h]
    · intro q hq
      obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
      obtain ⟨hq, h⟩ := Finset.mem_filter.1 hq
      rw [inner p hp q hq, if_neg (Ne.symm hne), if_pos h]
  exact ⟨Finset.sum_eq_zero (key Q₁ (by norm_num [Q₁])), Finset.sum_eq_zero (key Q₂ (by norm_num [Q₂]))⟩

/-- LEMMA 4.2 (2).  If X consists of 27 points, and any two of them have inner product 4/13, then X passes the
test for 2-designs. -/
theorem lemma_4_2_two {α : Type*} [DecidableEq α] (f : α → α → ℂ) (X : Finset α) (card : X.card = 27)
    (inner : ∀ p ∈ X, ∀ q ∈ X, f p q = if p = q then 1 else 4 / 13) : TwoDesignTest f X := by
  -- each point has inner product 1 with itself and 4/13 with the other 26
  have key : ∀ Q : ℂ → ℂ, Q 1 + 26 * Q (4 / 13) = 0 → ∀ p ∈ X, ∑ q ∈ X, Q (f p q) = 0 := by
    intro Q hQ p hp
    rw [← Finset.add_sum_erase _ _ hp, Finset.sum_congr rfl (g := fun _ => Q (4 / 13)), Finset.sum_const,
      Finset.card_erase_of_mem hp, card, inner p hp p hp, if_pos rfl]
    · simp only [nsmul_eq_mul]; push_cast; linear_combination hQ
    · intro q hq
      obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
      rw [inner p hp q hq, if_neg (Ne.symm hne)]
  exact ⟨Finset.sum_eq_zero (key Q₁ (by norm_num [Q₁])), Finset.sum_eq_zero (key Q₂ (by norm_num [Q₂]))⟩

/-- The annihilator polynomial of a set as in Lemma 4.2 (2) is Q₀ + Q₁, so the design is tight. -/
theorem annihilator_27 (α : ℂ) : 27 * ((α - 4 / 13) / (1 - 4 / 13)) = Q₀ α + Q₁ α := by
  unfold Q₀ Q₁; ring
/-- The annihilator polynomial of a set as in Lemma 4.2 (1). -/
theorem annihilator_39 (α : ℂ) : 39 * ((α - 0) / (1 - 0) * ((α - 1 / 3) / (1 - 1 / 3))) =
    Q₀ α + 4 / 7 * Q₁ α + 1 / 14 * Q₂ α := by
  unfold Q₀ Q₁ Q₂; ring

/-! ## 4.3 A warm-up: one line at a time -/

/-- E_k(d) = ⅓(e₀ + ω^k e_d + ω^{-k} e_{-d}). -/
noncomputable def E (k : ZMod 3) (d : GF27) : V := (1 / 3 : ℂ) • (e 0 + (χ k • e d + χ (-k) • e (-d)))

theorem E_mem (k : ZMod 3) (d : GF27) : E k d ∈ J := fun x => by
  have h1 : ∀ x y : GF27, e x (-y) = e (-x) y := fun x y => by
    simp only [e, neg_eq_iff_eq_neg]
  have h2 : ∀ x y : GF27, conj (e x y) = e x y := fun x y => by
    simp only [e]; split_ifs <;> simp
  simp only [E, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul, map_add, h1, h2, χ_conj, neg_neg, neg_zero]
  simp; ring
theorem E_trace (k : ZMod 3) (d : GF27) (hc : d ≠ 0) : tr (E k d) = 1 := by
  rw [tr_eq]; simp [E, e, hc, Ne.symm hc]

/-- LEMMA 4.3.  Each E_k(d) is a point of OP². -/
theorem lemma_4_3 (k : ZMod 3) (d : GF27) (hc : d ≠ 0) : IsPoint (E k d) := by
  rw [lemma_4_1 _ (E_mem k d) (E_trace k d hc)]
  intro q
  rw [form_expand]
  refine Finset.sum_eq_zero fun y _ => ?_
  have h2 : ∀ d : GF27, d + d = -d ∧ -d + -d = d := by decide +kernel
  have h3 : ∀ d : GF27, d ≠ 0 → d ≠ -d ∧ -d ≠ 0 := by decide +kernel
  have h4 : ∀ d : GF27, col 0 d = 0 ∧ col d 0 = 0 ∧ col (-d) d = 0 ∧ col d (-d) = 0 := fun d =>
    ⟨col_zero d, col_zero' d, by rw [col_comm, col_opposite], col_opposite d⟩
  have c1 : (d + y = 0) ↔ y = -d := ⟨fun h => by linear_combination h, fun h => by rw [h]; ring⟩
  have c2 : (-d + y = 0) ↔ y = d := ⟨fun h => by linear_combination h, fun h => by rw [h]; ring⟩
  have k1 : χ k * χ (-k) = 1 := χ_mul_neg k
  have k2 : χ k ^ 3 = 1 := χ_cubed k
  have k3 : χ (-k) ^ 3 = 1 := χ_cubed (-k)
  simp only [E, form_smul₁, form_smul₂, form_add₁, form_add₂, form_basis, t, φ, zero_add, add_zero, (h2 d).1,
    (h2 d).2, add_neg_cancel, neg_add_cancel, (h4 d).1, (h4 d).2.1, (h4 d).2.2.1, (h4 d).2.2.2,
    (h4 (-d)).1, (h4 (-d)).2.1, χ_zero, c1, c2, if_true, if_neg hc, if_neg (Ne.symm hc), if_neg (h3 d hc).1,
    if_neg (Ne.symm (h3 d hc).1), if_neg (h3 d hc).2, if_neg (Ne.symm (h3 d hc).2)]
  have e1 : χ k * χ k = χ (-k) := by linear_combination (χ (-k)) * k2 - (χ k) ^ 2 * k1
  have e2 : χ (-k) * χ (-k) = χ k := by linear_combination (χ k) * k3 - (χ (-k)) ^ 2 * k1
  by_cases y0 : y = 0
  · subst y0
    simp only [if_true, if_neg hc, if_neg (Ne.symm hc), if_neg (h3 d hc).2, if_neg (Ne.symm (h3 d hc).2)]
    linear_combination (-(q 0) / 9) * k1
  · by_cases yc : y = d
    · subst yc
      simp only [if_true, if_neg hc, if_neg (h3 y hc).1]
      linear_combination (q y / 9) * e1
    · by_cases yn : y = -d
      · subst yn
        simp only [if_true, if_neg (h3 d hc).2, if_neg (Ne.symm (h3 d hc).1)]
        linear_combination (q (-d) / 9) * e2
      · simp only [if_neg y0, if_neg yc, if_neg yn]; ring

theorem sum_zmod3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) : ∑ k, f k = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- The products of two points of the same frame. -/
theorem E_mul (k m : ZMod 3) (d : GF27) (hc : d ≠ 0) :
    E k d ⊙ E m d = ((1 / 3) * (1 + χ (k - m) + χ (m - k)) : ℂ) • E m d := by
  have hn : -d ≠ 0 := neg_ne_zero.2 hc
  have h3 : ∀ d : GF27, d ≠ 0 → d ≠ -d := by decide +kernel
  have c1 := eq_3_4 d d hc hc
  have c2 := eq_3_4 d (-d) hc hn
  have c3 := eq_3_4 (-d) d hn hc
  have c4 := eq_3_4 (-d) (-d) hn hn
  rw [if_pos rfl] at c1 c4
  rw [if_neg (h3 d hc), neg_neg, if_pos rfl] at c2
  rw [if_neg (Ne.symm (h3 d hc)), if_pos rfl] at c3
  rw [neg_neg] at c4
  have c5 : e d ⊙ e 0 = e d := by rw [mul_comm', e0_mul]
  have c6 : e (-d) ⊙ e 0 = e (-d) := by rw [mul_comm', e0_mul]
  have sq : ∀ m : ZMod 3, χ m * χ m = χ (-m) := fun m => by
    rw [← χ_add]; congr 1; exact (show ∀ m : ZMod 3, m + m = -m by decide) m
  have h1 := χ_mul_neg m
  have h2 := sq m
  have h4 := sq (-m)
  rw [neg_neg] at h4
  rw [show k - m = k + -m by ring, show m - k = m + -k by ring, χ_add, χ_add]
  simp only [E, mul_add_left, mul_add_right, mul_smul_left, mul_smul_right, e0_mul, c1, c2, c3, c4, c5, c6]
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (1 / 9) * (e d x * (-χ k * h1 - χ (-k) * h2) + e (-d) x * (-χ k * h4 - χ (-k) * h1))

theorem χ_sum (k : ZMod 3) : 1 + χ k + χ (-k) = if k = 0 then 3 else 0 := by
  have h3 : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
  rcases h3 k with rfl | rfl | rfl
  · simp; norm_num
  · rw [show (-1 : ZMod 3) = 2 from rfl, χ_one, χ_two, if_neg (by decide)]; linear_combination ω_rel
  · rw [show (-2 : ZMod 3) = 1 from rfl, χ_one, χ_two, if_neg (by decide)]; linear_combination ω_rel

/-- LEMMA 4.4.  For each d ≠ 0 the points E₀(d), E₁(d), E₂(d) form a Jordan frame: they are orthogonal
idempotents of trace 1 with sum e₀. -/
theorem lemma_4_4 (d : GF27) (hd : d ≠ 0) : (∀ k, IsPoint (E k d)) ∧
    (∀ k m, k ≠ m → E k d ⊙ E m d = 0) ∧ ∑ k, E k d = e 0 := by
  refine ⟨fun k => lemma_4_3 k d hd, fun k m h => ?_, ?_⟩
  · rw [E_mul k m d hd, show m - k = -(k - m) by ring, χ_sum, if_neg (sub_ne_zero.2 h)]; simp
  · have h3 : ∑ k : ZMod 3, χ k = 0 := by
      rw [sum_zmod3, χ_zero, χ_one, χ_two]; linear_combination ω_rel
    have h4 : ∑ k : ZMod 3, χ (-k) = 0 := by rw [← h3]; exact Equiv.sum_comp (Equiv.neg (ZMod 3)) χ
    funext x
    simp only [E, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h3, h4,
      Finset.sum_const, Finset.card_univ, ZMod.card]
    simp

theorem ip_E (k : ZMod 3) (c : GF27) (y : V) :
    ⟪E k c, y⟫ = y 0 + χ k * y (-c) + χ (-k) * y c := by
  have h : ∀ x, ⟪e x, y⟫ = 3 * y (-x) := fun x => by rw [ip_symm, ip_single]
  simp only [E, ip_smul, ip_add, h, neg_zero, neg_neg]; ring

/-- The inner products of the 39 points: 0 for two points of the same frame, and 1/3 for points of different frames. -/
theorem E_inner (j k : ZMod 3) (c c' : GF27) (hc : Sq c) (hc' : Sq c') :
    ⟪E j c, E k c'⟫ = if c = c' then (if j = k then 1 else 0) else 1 / 3 := by
  have n0 := ((Sq_iff c).1 hc).1
  have n0' := ((Sq_iff c').1 hc').1
  have nn : c' ≠ -c := fun h => (Sq_neg c n0).1 (h ▸ hc') hc
  have nn' : c ≠ -c' := fun h => (Sq_neg c' n0').1 (h ▸ hc) hc'
  rw [ip_E]
  by_cases h : c = c'
  · subst h
    have nc : -c ≠ c := Ne.symm nn
    simp only [E, e, Pi.smul_apply, Pi.add_apply, smul_eq_mul, if_true, neg_eq_zero,
      if_neg n0, if_neg (Ne.symm n0), if_neg nn, if_neg nc, zero_eq_neg, mul_zero, mul_one, zero_add, add_zero]
    have : χ j * χ (-k) = χ (j - k) ∧ χ (-j) * χ k = χ (-(j - k)) := by
      rw [← χ_add, ← χ_add]; constructor <;> congr 1 <;> ring
    have h0 : 1 + χ (j - k) + χ (-(j - k)) = if j = k then 3 else 0 := by
      by_cases hjk : j = k
      · subst hjk; simp; norm_num
      · rw [if_neg hjk]
        have h3 : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = 2 := by decide
        rcases h3 _ (sub_ne_zero.2 hjk) with h | h <;> rw [h]
        · rw [show (-1 : ZMod 3) = 2 from rfl, χ_one, χ_two]; linear_combination ω_rel
        · rw [show (-2 : ZMod 3) = 1 from rfl, χ_one, χ_two]; linear_combination ω_rel
    split_ifs at h0 ⊢ with hjk <;> linear_combination (1 / 3) * this.1 + (1 / 3) * this.2 + (1 / 3) * h0
  · have nc : ¬ -c = -c' := fun h' => h (neg_injective h')
    have nc2 : ¬ -c = c' := fun h' => nn h'.symm
    simp [E, e, n0, Ne.symm n0, Ne.symm n0', h, nc, nc2, nn', n0']

theorem E_injective : ∀ j k c c', Sq c → Sq c' → E j c = E k c' → j = k ∧ c = c' := by
  intro j k c c' hc hc' h
  have h1 := E_inner j k c c' hc hc'
  rw [← h, E_inner j j c c hc hc, if_pos rfl, if_pos rfl] at h1
  split_ifs at h1 with a b
  · exact ⟨b, a⟩
  · norm_num at h1
  · norm_num at h1

/-- The set of the 39 points E_k(d), where d runs over the 13 nonzero squares. -/
noncomputable def design39 : Finset V := by
  classical exact (univ ×ˢ univ.filter Sq).image fun s : ZMod 3 × GF27 => E s.1 s.2

theorem design39_injOn : Set.InjOn (fun s : ZMod 3 × GF27 => E s.1 s.2)
    (univ ×ˢ univ.filter Sq : Finset (ZMod 3 × GF27)) := by
  rintro ⟨j, c⟩ h1 ⟨k, c'⟩ h2 h
  simp at h1 h2
  obtain ⟨a, b⟩ := E_injective j k c c' h1 h2 h
  rw [a, b]
theorem card_design39 : design39.card = 39 := by
  classical
  unfold design39
  rw [Finset.card_image_of_injOn design39_injOn, Finset.card_product, card_squares]; rfl

/-- The 39 points pass the test for 2-designs. -/
theorem design39_test : TwoDesignTest ip design39 := by
  classical
  have hmem : ∀ p ∈ design39, ∃ k c, Sq c ∧ p = E k c := fun p hp => by
    simp only [design39, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨⟨k, c⟩, hc, h⟩ := hp; exact ⟨k, c, hc, h.symm⟩
  -- the frame of a point is found from its support
  let frame : V → Finset GF27 := fun p => univ.filter fun d => Sq d ∧ p d ≠ 0
  have hframe : ∀ k c, Sq c → frame (E k c) = {c} := by
    intro k c hc
    have n0 := ((Sq_iff c).1 hc).1
    ext d
    simp only [frame, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, h⟩
      by_contra hne
      have d0 := ((Sq_iff d).1 hd).1
      have dn : d ≠ -c := fun h => (Sq_neg c n0).1 (h ▸ hd) hc
      exact h (by simp [E, e, d0, hne, dn])
    · rintro rfl
      have nn : d ≠ -d := fun h => (Sq_neg d n0).1 (h ▸ hc) hc
      exact ⟨hc, by simp [E, e, n0, nn, χ_ne_zero]⟩
  refine lemma_4_2_one (ip) design39 frame card_design39 ?_ ?_
  · intro p hp
    obtain ⟨k, c, hc, rfl⟩ := hmem p hp
    have : (design39.filter fun q => frame q = frame (E k c)) = univ.image fun m => E m c := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hq, h⟩
        obtain ⟨m, c', hc', rfl⟩ := hmem q hq
        rw [hframe _ _ hc, hframe _ _ hc', Finset.singleton_inj] at h
        exact ⟨m, by rw [h]⟩
      · rintro ⟨m, rfl⟩
        refine ⟨?_, by rw [hframe _ _ hc, hframe _ _ hc]⟩
        simp only [design39, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(m, c), hc, rfl⟩
    rw [this, Finset.card_image_of_injective _ fun j m h => (E_injective j m c c hc hc h).1]; rfl
  · intro p hp q hq
    obtain ⟨j, c, hc, rfl⟩ := hmem p hp
    obtain ⟨k, c', hc', rfl⟩ := hmem q hq
    have hf : frame (E k c') = frame (E j c) ↔ c' = c := by rw [hframe _ _ hc, hframe _ _ hc', Finset.singleton_inj]
    simp only [E_inner j k c c' hc hc', hf]
    by_cases h : c = c'
    · subst h
      by_cases h' : j = k
      · simp [h']
      · rw [if_pos rfl, if_neg h', if_neg fun h => h' (E_injective j k c c hc hc h).1, if_pos rfl]
    · rw [if_neg h, if_neg fun h' => h (E_injective j k c c' hc hc' h').2, if_neg (Ne.symm h)]

/-! ## 4.4 All thirteen lines at once -/

/-- p = ⅓e₀ + Σ (z e_x + z̄ e_{-x}), over the nonzero squares x. -/
noncomputable def pt (z : ℂ) : V := fun x => if x = 0 then 1 / 3 else if Sq x then z else conj z

/-- The constant (5 - 3√-3)/9126. -/
noncomputable def z3 : ℂ := (5 - 3 * (Real.sqrt 3 * I)) / 9126

theorem z3_eq : z3 = 3 * (1 - 3 * ω) / 117 ^ 2 := by
  have h : (Real.sqrt 3 : ℂ) * I = 2 * ω + 1 := by
    apply Complex.ext <;> simp [ω] <;> ring
  unfold z3; rw [h]; ring

/-- A cube root exists. -/
theorem exists_z : ∃ z : ℂ, z ^ 3 = z3 :=
  ⟨z3 ^ ((3 : ℕ) : ℂ)⁻¹, Complex.cpow_nat_inv_pow z3 (by norm_num)⟩

theorem normSq_z {z : ℂ} (hz : z ^ 3 = z3) : normSq z = 1 / 117 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h1 : normSq z3 = (1 / 117) ^ 3 := by
    have : normSq (5 - 3 * ((Real.sqrt 3 : ℂ) * I)) = 52 := by
      rw [Complex.normSq_apply]; simp; nlinarith
    unfold z3
    rw [map_div₀, this, show (9126 : ℂ) = ((9126 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]; norm_num
  have h2 : normSq z ^ 3 = (1 / 117) ^ 3 := by rw [← map_pow, hz, h1]
  exact (pow_left_inj₀ (normSq_nonneg z) (by norm_num) (by norm_num)).1 h2
theorem z_conj {z : ℂ} (hz : z ^ 3 = z3) : z * conj z = 1 / 117 := by
  rw [Complex.mul_conj, normSq_z hz]; norm_num

theorem pt_mem (z : ℂ) : pt z ∈ J := fun x => by
  unfold pt
  by_cases h : x = 0
  · subst h; simp
  · have := Sq_neg x h
    by_cases h1 : Sq x
    · simp [h, h1, this]
    · simp [h, h1, this]
theorem pt_tr (z : ℂ) : tr (pt z) = 1 := by rw [tr_eq]; simp [pt]
theorem pt_σ (z : ℂ) (s : GF27) (hs : Sq s) : σ s (pt z) = pt z := by
  have hs0 : s ≠ 0 := ((Sq_iff s).1 hs).1
  funext x
  have h1 : x / s = 0 ↔ x = 0 := ⟨fun h => (div_eq_zero_iff.1 h).resolve_right hs0, fun h => by rw [h, zero_div]⟩
  have h2 : Sq (x / s) ↔ Sq x := by unfold Sq at *; rw [div_pow, hs, div_one]
  simp only [σ, pt, h1, h2]

/-- The equation at y, for an element fixed by σ_s, is the same as the equation at sy. -/
theorem equation_orbit (p : V) (s y : GF27) (hs : Sq s) (hp : σ s p = p) :
    ⟪p, p, e (s * y)⟫ = ⟪p, p, e y⟫ := by
  rw [← σ_basis s y ((Sq_iff s).1 hs).1]
  conv_lhs => rw [← hp]
  exact σ_preserves s hs p p (e y)

/-- The squares are the even powers of Z. -/
theorem squares_list : univ.filter Sq = ({1, Z ^ 2, Z ^ 4, Z ^ 6, Z ^ 8, Z ^ 10, Z ^ 12, Z ^ 14,
    Z ^ 16, Z ^ 18, Z ^ 20, Z ^ 22, Z ^ 24} : Finset GF27) := by
  decide +kernel

/-- The equation at y = 0: (1/3)² = 13|z|². -/
theorem equation_zero {z : ℂ} (hz : z ^ 3 = z3) : ⟪pt z, pt z, e 0⟫ = 0 := by
  rw [form_at_basis]
  have : ∀ d ∈ univ.filter Sq, φ 0 (0 + d) * pt z (0 + d) * pt z (0 - d) = z * conj z := by
    intro d hd
    have hd := (Finset.mem_filter.1 hd).2
    have h0 := ((Sq_iff d).1 hd).1
    have h1 : ¬ Sq (-d) := fun h => (Sq_neg d h0).1 h hd
    simp [φ, col_zero, pt, hd, h0, h1]
  rw [Finset.sum_congr rfl this, Finset.sum_const, card_squares, z_conj hz]
  simp [pt]; norm_num

/-- The equation at y = -1: z̄² = z/3 + 3ω z̄².  The line with direction 1 contributes z/3, the three lines with
directions Z⁴, Z¹⁰ and Z¹² have colour ω and contribute 3ω z̄², and the other nine lines fall into three groups
{Z², Z⁶, Z¹⁸}, {Z⁸, Z²⁰, Z²⁴}, {Z¹⁴, Z¹⁶, Z²²} with colours 1, ω, ω², which contribute 0. -/
theorem equation_neg_one {z : ℂ} (hz : z ^ 3 = z3) : ⟪pt z, pt z, e (-1)⟫ = 0 := by
  have c : col (-1) (-1 + 1) = 0 ∧ col (-1) (-1 + Z ^ 2) = 1 ∧ col (-1) (-1 + Z ^ 4) = 1 ∧ col (-1) (-1 + Z ^ 6) = 2 ∧
      col (-1) (-1 + Z ^ 8) = 1 ∧ col (-1) (-1 + Z ^ 10) = 1 ∧ col (-1) (-1 + Z ^ 12) = 1 ∧ col (-1) (-1 + Z ^ 14) = 0 ∧
      col (-1) (-1 + Z ^ 16) = 2 ∧ col (-1) (-1 + Z ^ 18) = 0 ∧ col (-1) (-1 + Z ^ 20) = 2 ∧ col (-1) (-1 + Z ^ 22) = 1 ∧
      col (-1) (-1 + Z ^ 24) = 0 := by decide +kernel
  have v0 : pt z (-1 + 1) = 1 / 3 := by simp [pt]
  have sqv : ∀ x : GF27, x ≠ 0 → Sq x → pt z x = z := fun x h h1 => by simp [pt, h, h1]
  have nsv : ∀ x : GF27, x ≠ 0 → ¬ Sq x → pt z x = conj z := fun x h h1 => by simp [pt, h, h1]
  have hconj : conj z ^ 3 = 3 * (1 - 3 * ω ^ 2) / 117 ^ 2 := by
    rw [← map_pow, hz, z3_eq, map_div₀, map_mul, map_sub, map_mul, map_pow, map_one, ω_conj,
      show conj (3 : ℂ) = 3 from Complex.conj_ofNat 3, show conj (117 : ℂ) = 117 from Complex.conj_ofNat 117]
  have hN := z_conj hz
  have key : z / 3 = (1 - 3 * ω) * conj z ^ 2 := by
    have h1 : z * conj z ^ 3 * 117 = conj z ^ 2 := by linear_combination 117 * conj z ^ 2 * hN
    rw [← h1, hconj]
    linear_combination (z / 13) * ω_rel - (3 * z / 13) * ω_cubed
  have hsum : ∀ f : GF27 → ℂ, ∑ d ∈ univ.filter Sq, f d = f 1 + f (Z ^ 2) + f (Z ^ 4) + f (Z ^ 6) + f (Z ^ 8) + f (Z ^ 10) + f (Z ^ 12)
      + f (Z ^ 14) + f (Z ^ 16) + f (Z ^ 18) + f (Z ^ 20) + f (Z ^ 22) + f (Z ^ 24) := by
    intro f
    have ne : ([1, Z ^ 2, Z ^ 4, Z ^ 6, Z ^ 8, Z ^ 10, Z ^ 12, Z ^ 14,
      Z ^ 16, Z ^ 18, Z ^ 20, Z ^ 22, Z ^ 24] : List GF27).Nodup := by decide +kernel
    have : univ.filter Sq = ([1, Z ^ 2, Z ^ 4, Z ^ 6, Z ^ 8, Z ^ 10, Z ^ 12, Z ^ 14,
      Z ^ 16, Z ^ 18, Z ^ 20, Z ^ 22, Z ^ 24] : List GF27).toFinset := by decide +kernel
    rw [this, List.sum_toFinset _ ne]; simp; ring
  rw [form_at_basis, hsum]
  simp only [φ, c, χ_zero, χ_one, χ_two]
  rw [v0, nsv (-1) (by decide +kernel) (by decide +kernel),
    sqv (-1 - 1) (by decide +kernel) (by decide +kernel),
    sqv (-1 + Z ^ 2) (by decide +kernel) (by decide +kernel), sqv (-1 - Z ^ 2) (by decide +kernel) (by decide +kernel),
    nsv (-1 + Z ^ 4) (by decide +kernel) (by decide +kernel), nsv (-1 - Z ^ 4) (by decide +kernel) (by decide +kernel),
    sqv (-1 + Z ^ 6) (by decide +kernel) (by decide +kernel), sqv (-1 - Z ^ 6) (by decide +kernel) (by decide +kernel),
    nsv (-1 + Z ^ 8) (by decide +kernel) (by decide +kernel), sqv (-1 - Z ^ 8) (by decide +kernel) (by decide +kernel),
    nsv (-1 + Z ^ 10) (by decide +kernel) (by decide +kernel), nsv (-1 - Z ^ 10) (by decide +kernel) (by decide +kernel),
    nsv (-1 + Z ^ 12) (by decide +kernel) (by decide +kernel), nsv (-1 - Z ^ 12) (by decide +kernel) (by decide +kernel),
    sqv (-1 + Z ^ 14) (by decide +kernel) (by decide +kernel), nsv (-1 - Z ^ 14) (by decide +kernel) (by decide +kernel),
    sqv (-1 + Z ^ 16) (by decide +kernel) (by decide +kernel), nsv (-1 - Z ^ 16) (by decide +kernel) (by decide +kernel),
    sqv (-1 + Z ^ 18) (by decide +kernel) (by decide +kernel), sqv (-1 - Z ^ 18) (by decide +kernel) (by decide +kernel),
    nsv (-1 + Z ^ 20) (by decide +kernel) (by decide +kernel), sqv (-1 - Z ^ 20) (by decide +kernel) (by decide +kernel),
    sqv (-1 + Z ^ 22) (by decide +kernel) (by decide +kernel), nsv (-1 - Z ^ 22) (by decide +kernel) (by decide +kernel),
    nsv (-1 + Z ^ 24) (by decide +kernel) (by decide +kernel), sqv (-1 - Z ^ 24) (by decide +kernel) (by decide +kernel)]
  linear_combination -key - (2 * z * conj z + z ^ 2) * ω_rel

/-- PROPOSITION 4.5.  If z³ = (5 - 3√-3)/9126, then p is a point of OP². -/
theorem prop_4_5 {z : ℂ} (hz : z ^ 3 = z3) : IsPoint (pt z) := by
  rw [lemma_4_1 _ (pt_mem z) (pt_tr z)]
  have hn := equation_neg_one hz
  -- the equations at y and -y are complex conjugates of each other
  have hmem : ∀ y, ⟪pt z, pt z, e (-y)⟫ = conj ⟪pt z, pt z, e y⟫ := fun y => by
    rw [form_conj, st_eq (pt_mem z), st_e]
  have hall : ∀ y, ⟪pt z, pt z, e y⟫ = 0 := by
    intro y
    by_cases h0 : y = 0
    · subst h0; exact equation_zero hz
    · by_cases hs : Sq y
      · have := equation_orbit (pt z) y 1 hs (pt_σ z y hs)
        rw [mul_one] at this
        rw [this, show (1 : GF27) = -(-1) by ring, hmem, hn, map_zero]
      · have hs' := (Sq_neg y h0).2 hs
        have := equation_orbit (pt z) (-y) (-1) hs' (pt_σ z _ hs')
        rw [show -y * -1 = y by ring] at this
        rw [this, hn]
  intro q
  rw [form_expand]
  exact Finset.sum_eq_zero fun y _ => by rw [hall y, mul_zero]

/-! ## 4.5 A tight 2-design -/

/-- P_v = g_v(p). -/
noncomputable def P (z : ℂ) (v : GF27) : V := g v (pt z)

theorem P_point {z : ℂ} (hz : z ^ 3 = z3) (v : GF27) : IsPoint (P z v) := by
  have h := prop_4_5 hz
  exact ⟨g_mem v h.1, by unfold P; rw [← g_mul, h.2.1], by unfold P; rw [g_tr, h.2.2]⟩

/-- |a_x|² = 1/117 for x ≠ 0. -/
theorem pt_norm {z : ℂ} (hz : z ^ 3 = z3) (x : GF27) :
    pt z x * pt z (-x) = if x = 0 then 1 / 9 else 1 / 117 := by
  rw [pt_mem z x]
  by_cases h : x = 0
  · subst h; simp [pt]; norm_num
  · by_cases h1 : Sq x
    · simp only [pt, if_neg h, if_pos h1]; exact z_conj hz
    · simp only [pt, if_neg h, if_neg h1, Complex.conj_conj]; rw [mul_comm]; exact z_conj hz

/-- THEOREM 4.6, inner products: ⟨P_u, P_v⟩ = 4/13 for u ≠ v. -/
theorem P_inner {z : ℂ} (hz : z ^ 3 = z3) (u v : GF27) :
    ⟪P z u, P z v⟫ = if u = v then 1 else 4 / 13 := by
  have h1 : ∀ x, P z u x * P z v (-x) = (1 / 117) * χ ((u - v) * x).b + (if x = 0 then 4 / 39 else 0) := by
    intro x
    have h2 := pt_norm hz x
    have h3 : χ (u * x).b * χ (v * -x).b = χ ((u - v) * x).b := by
      rw [← χ_add, ← add_b]; exact congrArg (fun t : GF27 => χ t.b) (by ring)
    simp only [P, g]
    rw [show χ (u * x).b * pt z x * (χ (v * -x).b * pt z (-x))
      = (χ (u * x).b * χ (v * -x).b) * (pt z x * pt z (-x)) by ring, h2, h3]
    by_cases h : x = 0
    · subst h; simp; norm_num
    · rw [if_neg h, if_neg h]; ring
  rw [ip_eq, Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_add_distrib, ← Finset.mul_sum, orthogonality]
  simp only [sub_eq_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> norm_num

theorem P_injective {z : ℂ} (hz : z ^ 3 = z3) : Function.Injective (P z) := by
  intro u v h
  have h1 := P_inner hz u v
  rw [h, P_inner hz v v, if_pos rfl] at h1
  split_ifs at h1 with h2
  · exact h2
  · norm_num at h1

/-- The set of the 27 points. -/
noncomputable def design27 (z : ℂ) : Finset V := by classical exact univ.image (P z)
theorem card_design27 {z : ℂ} (hz : z ^ 3 = z3) : (design27 z).card = 27 := by
  classical
  unfold design27
  rw [Finset.card_image_of_injective _ (P_injective hz), Finset.card_univ, card_GF27]

/-- THEOREM 4.6.  The 27 points P_v are points of OP² with pairwise inner products 4/13, and they pass the test for
2-designs.  The design is tight by `annihilator_27`. -/
theorem theorem_4_6 {z : ℂ} (hz : z ^ 3 = z3) : (∀ v, IsPoint (P z v)) ∧ (∀ u v, u ≠ v → ⟪P z u, P z v⟫ = 4 / 13) ∧
    (design27 z).card = 27 ∧ TwoDesignTest ip (design27 z) := by
  classical
  refine ⟨P_point hz, fun u v h => by rw [P_inner hz, if_neg h], card_design27 hz,
    lemma_4_2_two (ip) _ (card_design27 hz) ?_⟩
  intro p hp q hq
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hq
  rw [P_inner hz]; simp only [(P_injective hz).eq_iff]

/-- The symmetries permute the 27 points: g_u sends P_v to P_{u+v}, and σ_s sends P_v to P_{v/s}. -/
theorem g_on_P (z : ℂ) (u v : GF27) : g u (P z v) = P z (u + v) := g_g u v _
theorem σ_on_P (z : ℂ) (s v : GF27) (hs : Sq s) : σ s (P z v) = P z (v / s) := by
  have hs0 : s ≠ 0 := ((Sq_iff s).1 hs).1
  funext x
  have := congrFun (pt_σ z s hs) x
  simp only [σ] at this
  simp only [σ, P, g, this]
  have : v / s * x = v * (x / s) := by rw [div_mul_eq_mul_div, mul_div_assoc]
  rw [this]

/-! # Appendix A. An explicit isomorphism -/

/-! ## The octonions O = C ⊕ C³ -/

/-- An octonion (z, u) with z ∈ C and u ∈ C³, stored as the four complex numbers z, u₁, u₂, u₃. -/
def Oct : Type := Fin 4 → ℂ

namespace Oct
noncomputable instance : AddCommGroup Oct := inferInstanceAs (AddCommGroup (Fin 4 → ℂ))
noncomputable instance : Module ℝ Oct := inferInstanceAs (Module ℝ (Fin 4 → ℂ))
@[ext] theorem ext {x y : Oct} (h : ∀ i, x i = y i) : x = y := funext h
@[simp] theorem add_i (x y : Oct) (i : Fin 4) : (x + y) i = x i + y i := rfl
@[simp] theorem sub_i (x y : Oct) (i : Fin 4) : (x - y) i = x i - y i := rfl
@[simp] theorem zero_i (i : Fin 4) : (0 : Oct) i = 0 := rfl
@[simp] theorem smul_i (c : ℝ) (x : Oct) (i : Fin 4) : (c • x) i = (c : ℂ) * x i := rfl

/-- (z, u)(w, v) = (zw - u*v, z̄ v + w u - conj(u × v)). -/
noncomputable instance : Mul Oct := ⟨fun x y =>
  ![x 0 * y 0 - (conj (x 1) * y 1 + conj (x 2) * y 2 + conj (x 3) * y 3),
    conj (x 0) * y 1 + y 0 * x 1 - conj (x 2 * y 3 - x 3 * y 2),
    conj (x 0) * y 2 + y 0 * x 2 - conj (x 3 * y 1 - x 1 * y 3),
    conj (x 0) * y 3 + y 0 * x 3 - conj (x 1 * y 2 - x 2 * y 1)]⟩
/-- The conjugate of (z, u) is (z̄, -u). -/
noncomputable instance : Star Oct := ⟨fun x => ![conj (x 0), -x 1, -x 2, -x 3]⟩
noncomputable instance : One Oct := ⟨![1, 0, 0, 0]⟩

@[simp] theorem mul_0 (x y : Oct) : (x * y) 0 =
    x 0 * y 0 - (conj (x 1) * y 1 + conj (x 2) * y 2 + conj (x 3) * y 3) := rfl
@[simp] theorem mul_1 (x y : Oct) : (x * y) 1 =
    conj (x 0) * y 1 + y 0 * x 1 - conj (x 2 * y 3 - x 3 * y 2) := rfl
@[simp] theorem mul_2 (x y : Oct) : (x * y) 2 =
    conj (x 0) * y 2 + y 0 * x 2 - conj (x 3 * y 1 - x 1 * y 3) := rfl
@[simp] theorem mul_3 (x y : Oct) : (x * y) 3 =
    conj (x 0) * y 3 + y 0 * x 3 - conj (x 1 * y 2 - x 2 * y 1) := rfl
@[simp] theorem star_0 (x : Oct) : (star x) 0 = conj (x 0) := rfl
@[simp] theorem star_1 (x : Oct) : (star x) 1 = -x 1 := rfl
@[simp] theorem star_2 (x : Oct) : (star x) 2 = -x 2 := rfl
@[simp] theorem star_3 (x : Oct) : (star x) 3 = -x 3 := rfl
@[simp] theorem one_0 : (1 : Oct) 0 = 1 := rfl
@[simp] theorem one_1 : (1 : Oct) 1 = 0 := rfl
@[simp] theorem one_2 : (1 : Oct) 2 = 0 := rfl
@[simp] theorem one_3 : (1 : Oct) 3 = 0 := rfl

theorem ext4 {x y : Oct} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) (h3 : x 3 = y 3) : x = y := by
  ext i; fin_cases i <;> assumption

/-- The norm |x|². -/
noncomputable def nsq (x : Oct) : ℝ := normSq (x 0) + normSq (x 1) + normSq (x 2) + normSq (x 3)
/-- The norm as a complex number, for use in polynomial identities. -/
noncomputable def nC (x : Oct) : ℂ :=
  conj (x 0) * x 0 + conj (x 1) * x 1 + conj (x 2) * x 2 + conj (x 3) * x 3
theorem nC_eq (x : Oct) : nC x = (nsq x : ℂ) := by
  simp only [nC, nsq, ← Complex.normSq_eq_conj_mul_self]; push_cast; rfl

/-! The next facts identify this algebra: it is an 8-dimensional real algebra with identity and a
positive definite multiplicative norm, so by Hurwitz' theorem it is the algebra of octonions. -/
theorem finrank : Module.finrank ℝ Oct = 8 := by
  have : Module.finrank ℝ (Fin 4 → ℂ) = 8 := by
    rw [Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex]
  exact this
theorem one_mul' (x : Oct) : 1 * x = x := by apply ext4 <;> simp
theorem mul_one' (x : Oct) : x * 1 = x := by apply ext4 <;> simp
theorem add_mul' (x y w : Oct) : (x + y) * w = x * w + y * w := by apply ext4 <;> simp <;> ring
theorem mul_add' (x y w : Oct) : w * (x + y) = w * x + w * y := by apply ext4 <;> simp <;> ring
theorem smul_mul' (c : ℝ) (x y : Oct) : (c • x) * y = c • (x * y) := by apply ext4 <;> simp <;> ring
theorem mul_smul' (c : ℝ) (x y : Oct) : x * (c • y) = c • (x * y) := by apply ext4 <;> simp <;> ring
theorem nsq_pos (x : Oct) (h : x ≠ 0) : 0 < nsq x := by
  have h0 := normSq_nonneg (x 0); have h1 := normSq_nonneg (x 1)
  have h2 := normSq_nonneg (x 2); have h3 := normSq_nonneg (x 3)
  by_contra hc
  unfold nsq at hc
  apply h
  apply ext4 <;> apply normSq_eq_zero.1 <;> linarith
theorem nsq_mul (x y : Oct) : nsq (x * y) = nsq x * nsq y := by
  have : nC (x * y) = nC x * nC y := by
    simp only [nC, mul_0, mul_1, mul_2, mul_3, map_add, map_sub, map_mul, Complex.conj_conj]; ring
  rw [nC_eq, nC_eq, nC_eq] at this; exact_mod_cast this
theorem mul_star_self (x : Oct) : x * star x = nsq x • (1 : Oct) := by
  apply ext4 <;> simp [← nC_eq, nC] <;> ring
theorem star_mul' (x y : Oct) : star (x * y) = star y * star x := by
  apply ext4 <;> simp <;> ring
theorem star_star' (x : Oct) : star (star x) = x := by apply ext4 <;> simp
/-- O is alternative, but not associative. -/
theorem alternative (x y : Oct) : x * (x * y) = (x * x) * y ∧ (y * x) * x = y * (x * x) := by
  constructor <;> apply ext4 <;> simp <;> ring
end Oct

/-! ## A.1 Hermitian octonionic matrices -/

abbrev MatO := Matrix (Fin 3) (Fin 3) Oct

/-- Herm(3, O): the 3 × 3 octonionic matrices equal to their conjugate transpose. -/
def HermO : Submodule ℝ MatO where
  carrier := {M | ∀ i j, M j i = star (M i j)}
  add_mem' := fun {M N} hM hN i j => by
    rw [Matrix.add_apply, Matrix.add_apply, hM i j, hN i j]; apply Oct.ext4 <;> simp <;> ring
  zero_mem' := fun i j => by apply Oct.ext4 <;> simp
  smul_mem' := fun c M hM i j => by
    rw [Matrix.smul_apply, Matrix.smul_apply, hM i j]; apply Oct.ext4 <;> simp

theorem mem_HermO (M : MatO) : M ∈ HermO ↔ M.conjTranspose = M :=
  ⟨fun h => by ext1 i j; exact (h j i).symm, fun h i j => (congrFun (congrFun h j) i).symm⟩

/-- The symmetrised matrix product ½(MN + NM). -/
noncomputable def jord (M N : MatO) : MatO := (1 / 2 : ℝ) • (M * N + N * M)

/-- The trace of a hermitian octonionic matrix (the diagonal entries are real). -/
def trO (M : MatO) : ℂ := M 0 0 0 + M 1 1 0 + M 2 2 0

/-- The octonionic determinant α₁α₂α₃ - Σ αᵢ|oᵢ|² + 2Re((o₁o₂)o₃). -/
noncomputable def detO (M : MatO) : ℂ :=
  M 0 0 0 * M 1 1 0 * M 2 2 0
  - (M 0 0 0 * (M 1 2).nC + M 1 1 0 * (M 2 0).nC + M 2 2 0 * (M 0 1).nC)
  + ((M 1 2 * M 2 0 * M 0 1) 0 + conj ((M 1 2 * M 2 0 * M 0 1) 0))

/-- The octonionic matrix of a pair (A, B): the diagonal and the complex components come from A, and the
rows of B are the three vectors u₁, u₂, u₃. -/
def toO (A B : Matrix (Fin 3) (Fin 3) ℂ) : MatO := fun i j =>
  if i = j then ![A i i, 0, 0, 0]
  else if j = i + 1 then ![A i j, B (i + 2) 0, B (i + 2) 1, B (i + 2) 2]
  else ![A i j, -B (j + 2) 0, -B (j + 2) 1, -B (j + 2) 2]

section
variable (A B : Matrix (Fin 3) (Fin 3) ℂ)
@[simp] theorem toO_00 : toO A B 0 0 = ![A 0 0, 0, 0, 0] := rfl
@[simp] theorem toO_11 : toO A B 1 1 = ![A 1 1, 0, 0, 0] := rfl
@[simp] theorem toO_22 : toO A B 2 2 = ![A 2 2, 0, 0, 0] := rfl
@[simp] theorem toO_12 : toO A B 1 2 = ![A 1 2, B 0 0, B 0 1, B 0 2] := rfl
@[simp] theorem toO_20 : toO A B 2 0 = ![A 2 0, B 1 0, B 1 1, B 1 2] := rfl
@[simp] theorem toO_01 : toO A B 0 1 = ![A 0 1, B 2 0, B 2 1, B 2 2] := rfl
@[simp] theorem toO_21 : toO A B 2 1 = ![A 2 1, -B 0 0, -B 0 1, -B 0 2] := rfl
@[simp] theorem toO_02 : toO A B 0 2 = ![A 0 2, -B 1 0, -B 1 1, -B 1 2] := rfl
@[simp] theorem toO_10 : toO A B 1 0 = ![A 1 0, -B 2 0, -B 2 1, -B 2 2] := rfl
end

/-- LEMMA A.1.  det(A, B) = det A + det B + det B* - tr(ABB*) for hermitian A. -/
theorem lemma_A_1 (A B : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.conjTranspose = A) :
    detO (toO A B) = A.det + B.det + B.conjTranspose.det - (A * B * B.conjTranspose).trace := by
  have h : ∀ i j, conj (A i j) = A j i := fun i j => congrFun (congrFun hA j) i
  simp only [detO, toO_00, toO_11, toO_22, toO_12, toO_20, toO_01, Oct.nC, Oct.mul_0, Oct.mul_1, Oct.mul_2,
    Oct.mul_3, Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.conjTranspose_apply, Matrix.cons_val, map_add, map_sub, map_mul, Complex.conj_conj, h,
    RCLike.star_def]
  ring

theorem toO_mem (A B : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.conjTranspose = A) : toO A B ∈ HermO := by
  have h : ∀ i j, conj (A i j) = A j i := fun i j => congrFun (congrFun hA j) i
  intro i j
  fin_cases i <;> fin_cases j <;> apply Oct.ext4 <;> simp [h]

/-- The pair (A, B) of an octonionic matrix. -/
def partA (M : MatO) : Matrix (Fin 3) (Fin 3) ℂ := fun i j => M i j 0
def partB (M : MatO) : Matrix (Fin 3) (Fin 3) ℂ := fun i k => M (i + 1) (i + 2) k.succ

theorem partA_herm {M : MatO} (hM : M ∈ HermO) : (partA M).conjTranspose = partA M := by
  ext i j; simp only [Matrix.conjTranspose_apply, partA, hM j i]; rfl
theorem diag_zero {M : MatO} (hM : M ∈ HermO) (i : Fin 3) : M i i 1 = 0 ∧ M i i 2 = 0 ∧ M i i 3 = 0 := by
  have h := hM i i
  refine ⟨?_, ?_, ?_⟩
  · have := congrFun h 1; simp only [Oct.star_1] at this; linear_combination (1 / 2) * this
  · have := congrFun h 2; simp only [Oct.star_2] at this; linear_combination (1 / 2) * this
  · have := congrFun h 3; simp only [Oct.star_3] at this; linear_combination (1 / 2) * this
theorem toO_parts {M : MatO} (hM : M ∈ HermO) : toO (partA M) (partB M) = M := by
  have d := diag_zero hM
  have h1 := hM 1 2; have h2 := hM 2 0; have h3 := hM 0 1
  ext1 i j
  fin_cases i <;> fin_cases j
  · exact Oct.ext4 rfl (d 0).1.symm (d 0).2.1.symm (d 0).2.2.symm
  · exact Oct.ext4 rfl rfl rfl rfl
  · exact Oct.ext4 rfl (congrFun h2 1).symm (congrFun h2 2).symm (congrFun h2 3).symm
  · exact Oct.ext4 rfl (congrFun h3 1).symm (congrFun h3 2).symm (congrFun h3 3).symm
  · exact Oct.ext4 rfl (d 1).1.symm (d 1).2.1.symm (d 1).2.2.symm
  · exact Oct.ext4 rfl rfl rfl rfl
  · exact Oct.ext4 rfl rfl rfl rfl
  · exact Oct.ext4 rfl (congrFun h1 1).symm (congrFun h1 2).symm (congrFun h1 3).symm
  · exact Oct.ext4 rfl (d 2).1.symm (d 2).2.1.symm (d 2).2.2.symm

/-- The inner product tr(M ∘ N) of Herm(3, O). -/
noncomputable def ipO (M N : MatO) : ℂ := trO (jord M N)
/-- The symmetric trilinear form with ⟨M, M, M⟩ = det M. -/
noncomputable def formO (M N R : MatO) : ℂ := (1 / 6) *
  (detO (M + N + R) - detO (M + N) - detO (M + R) - detO (N + R) + detO M + detO N + detO R)

theorem toO_add (A B A' B' : Matrix (Fin 3) (Fin 3) ℂ) : toO A B + toO A' B' = toO (A + A') (B + B') := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> apply Oct.ext4 <;> simp <;> ring

theorem toO_smul (c : ℝ) (A B : Matrix (Fin 3) (Fin 3) ℂ) : c • toO A B = toO ((c : ℂ) • A) ((c : ℂ) • B) := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> apply Oct.ext4 <;> simp

/-- A hermitian octonionic matrix in coordinates. -/
noncomputable def H (a : Fin 3 → ℂ) (o : Fin 3 → Oct) : MatO := fun i j =>
  if i = j then ![a i, 0, 0, 0] else if j = i + 1 then o (i + 2) else star (o (j + 2))
section
variable (a : Fin 3 → ℂ) (o : Fin 3 → Oct)
theorem H_00 : H a o 0 0 = ![a 0, 0, 0, 0] := rfl
theorem H_11 : H a o 1 1 = ![a 1, 0, 0, 0] := rfl
theorem H_22 : H a o 2 2 = ![a 2, 0, 0, 0] := rfl
theorem H_12 : H a o 1 2 = o 0 := rfl
theorem H_20 : H a o 2 0 = o 1 := rfl
theorem H_01 : H a o 0 1 = o 2 := rfl
theorem H_21 : H a o 2 1 = star (o 0) := rfl
theorem H_02 : H a o 0 2 = star (o 1) := rfl
theorem H_10 : H a o 1 0 = star (o 2) := rfl
end
theorem exists_H {M : MatO} (hM : M ∈ HermO) : ∃ a o, M = H a o ∧ ∀ i, conj (a i) = a i := by
  have d := diag_zero hM
  refine ⟨fun i => M i i 0, ![M 1 2, M 2 0, M 0 1], ?_, fun i => (congrFun (hM i i) 0).symm⟩
  ext1 i j
  fin_cases i <;> fin_cases j
  · exact Oct.ext4 rfl (d 0).1 (d 0).2.1 (d 0).2.2
  · rfl
  · exact hM 2 0
  · exact hM 0 1
  · exact Oct.ext4 rfl (d 1).1 (d 1).2.1 (d 1).2.2
  · rfl
  · rfl
  · exact hM 1 2
  · exact Oct.ext4 rfl (d 2).1 (d 2).2.1 (d 2).2.2

/-! The inner product and the product of Herm(3, O) come from the determinant by the same formulas (3.2).
This is Freudenthal's result; here it is verified by multiplying out the octonionic matrices. -/

theorem jord_H (a b : Fin 3 → ℂ) (o p : Fin 3 → Oct) :
    ipO (H a o) (H b p) = a 0 * b 0 + a 1 * b 1 + a 2 * b 2
      + ∑ i, (conj (o i 0) * p i 0 + o i 0 * conj (p i 0) + conj (o i 1) * p i 1 + o i 1 * conj (p i 1)
        + conj (o i 2) * p i 2 + o i 2 * conj (p i 2) + conj (o i 3) * p i 3 + o i 3 * conj (p i 3)) := by
  simp only [ipO, trO, jord, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three,
    H_00, H_11, H_22, H_12, H_20, H_01, H_21, H_02, H_10, Oct.smul_i, Oct.add_i, Oct.mul_0, Oct.star_0,
    Oct.star_1, Oct.star_2, Oct.star_3, Matrix.cons_val, map_neg, map_zero, Complex.conj_conj]
  push_cast
  ring

theorem H_add (a b : Fin 3 → ℂ) (o p : Fin 3 → Oct) : H a o + H b p = H (a + b) (o + p) := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> apply Oct.ext4 <;> simp [H] <;> ring

/-- The determinant in coordinates. -/
theorem detO_H (a : Fin 3 → ℂ) (o : Fin 3 → Oct) : detO (H a o) = a 0 * a 1 * a 2
    - (a 0 * (o 0).nC + a 1 * (o 1).nC + a 2 * (o 2).nC)
    + ((o 0 * o 1 * o 2) 0 + conj ((o 0 * o 1 * o 2) 0)) := by
  simp only [detO, H_00, H_11, H_22, H_12, H_20, H_01, Matrix.cons_val]
theorem one_H : (1 : MatO) = H 1 0 := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> apply Oct.ext4 <;> simp [H, Matrix.one_apply]

/-- For hermitian M, N: tr(M ∘ N) = tr(M)tr(N) - 6⟨M, N, 1⟩. -/
theorem ipO_eq {M N : MatO} (hM : M ∈ HermO) (hN : N ∈ HermO) : ipO M N = trO M * trO N - 6 * formO M N 1 := by
  obtain ⟨a, o, rfl, ha⟩ := exists_H hM
  obtain ⟨b, p, rfl, hb⟩ := exists_H hN
  rw [jord_H a b o p, one_H]
  simp only [formO, H_add, detO_H, Pi.add_apply, Oct.nC, Oct.add_i, Oct.mul_0, Oct.mul_1, Oct.mul_2,
    Oct.mul_3, Pi.one_apply, Pi.zero_apply, Oct.zero_i, map_add, map_sub, map_mul, map_zero, Complex.conj_conj,
    Fin.sum_univ_three, trO, H_00, H_11, H_22, Matrix.cons_val]
  ring

/-- The polar form of |x|², and the trilinear form 2Re((xy)w). -/
noncomputable def bl (x y : Oct) : ℂ :=
  conj (x 0) * y 0 + x 0 * conj (y 0) + conj (x 1) * y 1 + x 1 * conj (y 1)
    + conj (x 2) * y 2 + x 2 * conj (y 2) + conj (x 3) * y 3 + x 3 * conj (y 3)
noncomputable def tp (x y w : Oct) : ℂ := (x * y * w) 0 + conj ((x * y * w) 0)
theorem nC_add (x y : Oct) : (x + y).nC = x.nC + y.nC + bl x y := by
  simp only [Oct.nC, bl, Oct.add_i, map_add]; ring
theorem bl_add (x y w : Oct) : bl (x + y) w = bl x w + bl y w := by
  simp only [bl, Oct.add_i, map_add]; ring
theorem tp_add₁ (x x' y w : Oct) : tp (x + x') y w = tp x y w + tp x' y w := by
  simp only [tp, Oct.add_mul', Oct.add_i, map_add]; ring
theorem tp_add₂ (x y y' w : Oct) : tp x (y + y') w = tp x y w + tp x y' w := by
  simp only [tp, Oct.add_mul', Oct.mul_add', Oct.add_i, map_add]; ring
theorem tp_add₃ (x y w w' : Oct) : tp x y (w + w') = tp x y w + tp x y w' := by
  simp only [tp, Oct.mul_add', Oct.add_i, map_add]; ring

/-- The trilinear form of the determinant, written out. -/
theorem formO_H (a b c : Fin 3 → ℂ) (o p q : Fin 3 → Oct) : 6 * formO (H a o) (H b p) (H c q) =
    (a 0 * b 1 * c 2 + a 0 * c 1 * b 2 + b 0 * a 1 * c 2 + b 0 * c 1 * a 2 + c 0 * a 1 * b 2 + c 0 * b 1 * a 2)
    - ∑ i, (a i * bl (p i) (q i) + b i * bl (o i) (q i) + c i * bl (o i) (p i))
    + (tp (o 0) (p 1) (q 2) + tp (o 0) (q 1) (p 2) + tp (p 0) (o 1) (q 2) + tp (p 0) (q 1) (o 2)
      + tp (q 0) (o 1) (p 2) + tp (q 0) (p 1) (o 2)) := by
  have hd : ∀ (a : Fin 3 → ℂ) (o : Fin 3 → Oct), detO (H a o) = a 0 * a 1 * a 2
    - (a 0 * (o 0).nC + a 1 * (o 1).nC + a 2 * (o 2).nC) + tp (o 0) (o 1) (o 2) := detO_H
  simp only [formO, H_add, hd, Pi.add_apply, nC_add, bl_add, tp_add₁, tp_add₂, tp_add₃, Fin.sum_univ_three]
  ring

theorem re_of_real {a : ℂ} (h : conj a = a) : (a.re : ℂ) = a := Complex.conj_eq_iff_re.1 h

/-- The symmetrised product of two hermitian matrices, multiplied out. -/
theorem jord_HH (a b : Fin 3 → ℂ) (o p : Fin 3 → Oct) (ha : ∀ i, conj (a i) = a i) (hb : ∀ i, conj (b i) = b i) :
    jord (H a o) (H b p) =
      H ![a 0 * b 0 + (1 / 2) * (bl (o 1) (p 1) + bl (o 2) (p 2)),
          a 1 * b 1 + (1 / 2) * (bl (o 2) (p 2) + bl (o 0) (p 0)),
          a 2 * b 2 + (1 / 2) * (bl (o 0) (p 0) + bl (o 1) (p 1))]
        ![(1 / 2 : ℝ) • (star (p 1 * o 2) + star (o 1 * p 2) + ((a 1).re + (a 2).re) • p 0 + ((b 1).re + (b 2).re) • o 0),
          (1 / 2 : ℝ) • (star (p 2 * o 0) + star (o 2 * p 0) + ((a 2).re + (a 0).re) • p 1 + ((b 2).re + (b 0).re) • o 1),
          (1 / 2 : ℝ) • (star (p 0 * o 1) + star (o 0 * p 1) + ((a 0).re + (a 1).re) • p 2 + ((b 0).re + (b 1).re) • o 2)] := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> apply Oct.ext4 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, jord, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_three, H_00, H_11, H_22, H_12, H_20, H_01, H_21, H_02, H_10, Matrix.cons_val,
      Oct.smul_i, Oct.add_i, Oct.mul_0, Oct.mul_1, Oct.mul_2, Oct.mul_3, Oct.star_0, Oct.star_1, Oct.star_2,
      Oct.star_3, map_add, map_sub, map_mul, map_neg, map_zero, Complex.conj_conj, Complex.conj_ofReal,
      Complex.ofReal_add, ha, hb, fun i => re_of_real (ha i), fun i => re_of_real (hb i), bl] <;>
    push_cast <;> ring1

/-- 2Re((xy)w) is the inner product of conj(xy) and w. -/
theorem bl_star_mul (x y w : Oct) : bl (star (x * y)) w = tp x y w := by
  simp only [bl, tp, Oct.star_0, Oct.star_1, Oct.star_2, Oct.star_3, Oct.mul_0, Oct.mul_1, Oct.mul_2, Oct.mul_3,
    map_add, map_sub, map_mul, map_neg, Complex.conj_conj]; ring
theorem bl_smul (r : ℝ) (x y : Oct) : bl (r • x) y = r * bl x y := by
  simp only [bl, Oct.smul_i, map_mul, Complex.conj_ofReal]; ring
theorem tp_cycle (x y w : Oct) : tp y w x = tp x y w := by
  simp only [tp, Oct.mul_0, Oct.mul_1, Oct.mul_2, Oct.mul_3, map_add, map_sub, map_mul, Complex.conj_conj]; ring
theorem ipO_H (a b : Fin 3 → ℂ) (o p : Fin 3 → Oct) : ipO (H a o) (H b p) =
    a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + bl (o 0) (p 0) + bl (o 1) (p 1) + bl (o 2) (p 2) := by
  rw [jord_H, Fin.sum_univ_three]; simp only [bl]; ring
theorem trO_H (a : Fin 3 → ℂ) (o : Fin 3 → Oct) : trO (H a o) = a 0 + a 1 + a 2 := by
  simp only [trO, H_00, H_11, H_22, Matrix.cons_val]

/-- For hermitian M, N, R: the last line of (3.2) holds for the symmetrised matrix product. -/
theorem freudenthal {M N R : MatO} (hM : M ∈ HermO) (hN : N ∈ HermO) (hR : R ∈ HermO) :
    ipO (jord M N) R = 3 * formO M N R
      + (1 / 2) * (trO M * ipO N R + trO N * ipO M R + trO R * ipO M N - trO M * trO N * trO R) := by
  obtain ⟨a, o, rfl, ha⟩ := exists_H hM
  obtain ⟨b, p, rfl, hb⟩ := exists_H hN
  obtain ⟨c, q, rfl, hc⟩ := exists_H hR
  have ra := fun i => re_of_real (ha i)
  have rb := fun i => re_of_real (hb i)
  rw [show 3 * formO (H a o) (H b p) (H c q) = (1 / 2) * (6 * formO (H a o) (H b p) (H c q)) by ring, formO_H,
    jord_HH a b o p ha hb, ipO_H, ipO_H, ipO_H, ipO_H, trO_H, trO_H, trO_H, Fin.sum_univ_three]
  simp only [Matrix.cons_val, bl_add, bl_smul, bl_star_mul, Complex.ofReal_add, ra, rb]
  rw [tp_cycle (q 0) (p 1) (o 2), tp_cycle (q 0) (o 1) (p 2), tp_cycle (q 1) (p 2) (o 0), tp_cycle (o 0) (q 1) (p 2),
    tp_cycle (q 1) (o 2) (p 0), tp_cycle (p 0) (q 1) (o 2)]
  push_cast
  ring

theorem jord_mem {M N : MatO} (hM : M ∈ HermO) (hN : N ∈ HermO) : jord M N ∈ HermO := by
  refine HermO.smul_mem _ fun i j => ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_three]
  have s : ∀ x y : Oct, star (x + y) = star x + star y := fun x y => by apply Oct.ext4 <;> simp <;> ring
  have hM' : ∀ i j, star (M i j) = M j i := fun i j => (hM i j).symm
  have hN' : ∀ i j, star (N i j) = N j i := fun i j => (hN i j).symm
  simp only [s, Oct.star_mul', hM', hN']
  abel

/-- The inner product of Herm(3, O) is positive definite. -/
theorem ipO_definite {M : MatO} (hM : M ∈ HermO) (h : ipO M M = 0) : M = 0 := by
  obtain ⟨a, o, rfl, ha⟩ := exists_H hM
  rw [jord_H a a o o] at h
  have hr : ∀ i, a i * a i = ((normSq (a i) : ℝ) : ℂ) := fun i => by rw [← Complex.mul_conj, ha]
  have hh : ((normSq (a 0) + normSq (a 1) + normSq (a 2) + 2 * ((o 0).nsq + (o 1).nsq + (o 2).nsq) : ℝ) : ℂ) = 0 := by
    rw [← h, hr, hr, hr]; push_cast; simp only [← Oct.nC_eq, Oct.nC, Fin.sum_univ_three]; ring
  have h1 : normSq (a 0) + normSq (a 1) + normSq (a 2) + 2 * ((o 0).nsq + (o 1).nsq + (o 2).nsq) = 0 := by
    exact_mod_cast hh
  have p := fun i => normSq_nonneg (a i)
  have q : ∀ i, 0 ≤ (o i).nsq := fun i => by
    by_cases h0 : o i = 0
    · rw [h0]; simp [Oct.nsq]
    · exact (Oct.nsq_pos _ h0).le
  have p0 := p 0; have p1 := p 1; have p2 := p 2; have q0 := q 0; have q1 := q 1; have q2 := q 2
  have a0 : ∀ i, a i = 0 := by
    intro i; apply normSq_eq_zero.1; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have o0 : ∀ i, o i = 0 := by
    intro i; by_contra hne
    have := Oct.nsq_pos _ hne
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this <;> linarith
  rw [show a = 0 from funext a0, show o = 0 from funext o0]
  ext1 i j
  fin_cases i <;> fin_cases j <;> apply Oct.ext4 <;> simp [H]

/-! ## A.2 Twenty-seven unitary matrices -/

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ
/-- The index i ∈ {0, 1, 2} as an element of GF(3). -/
def ix (i : Fin 3) : ZMod 3 := i

/-- R is a cyclic permutation matrix, and T a diagonal matrix of cube roots of unity. -/
noncomputable def R : Mat3 := fun i j => if ix j = ix i + 1 then 1 else 0
noncomputable def T : Mat3 := fun i j => if i = j then χ (-ix i) else 0

theorem RT_relations : R ^ 3 = 1 ∧ T ^ 3 = 1 ∧ T * R = ω • (R * T) := by
  have c := ω_cubed
  have v : ix 0 = 0 ∧ ix 1 = 1 ∧ ix 2 = 2 ∧ (-1 : ZMod 3) = 2 ∧ (-2 : ZMod 3) = 1 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have d : (1 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 0 ∧ (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 2 ∧
    (2 : ZMod 3) ≠ 1 ∧ (1 : ZMod 3) + 1 = 2 ∧ (2 : ZMod 3) + 1 = 0 := by decide
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three, R, T, v, d, χ_one, χ_two] <;>
    first | linear_combination c | linear_combination -c | linear_combination (ω ^ 3 + 1) * c

/-- q(x) = -a²b + b²c + c²a -/
def q (x : GF27) : ZMod 3 := -(x.a ^ 2 * x.b) + x.b ^ 2 * x.c + x.c ^ 2 * x.a
/-- D_x = ω^{-bc} R^b T^c  and  W_x = ω^{q(x)} D_x. -/
noncomputable def D (x : GF27) : Mat3 := χ (-(x.b * x.c)) • (R ^ x.b.val * T ^ x.c.val)
noncomputable def W (x : GF27) : Mat3 := χ (q x) • D x

/-- The entries of D_x. -/
theorem D_apply (x : GF27) (i j : Fin 3) :
    D x i j = if ix j = ix i + x.b then χ (-(x.b * x.c) - x.c * ix j) else 0 := by
  have hR : ∀ n : ℕ, ∀ i j, (R ^ n) i j = if ix j = ix i + n then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      intro i j
      have : (i = j) ↔ ix j = ix i := ⟨fun h => by rw [h], fun h => (show j = i from h).symm⟩
      simp [Matrix.one_apply, this]
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (show Fin 3 from (ix j - 1 : ZMod 3))]
      · rw [ih]
        have e : ix (show Fin 3 from (ix j - 1 : ZMod 3)) = ix j - 1 := rfl
        simp only [R, e, sub_add_cancel, if_true, mul_one]
        congr 1
        rw [eq_iff_iff, sub_eq_iff_eq_add]; push_cast; rw [add_assoc]
      · intro k _ hk
        have : ¬ ix j = ix k + 1 := fun h => hk (show k = (show Fin 3 from (ix j - 1 : ZMod 3)) from by
          show ix k = ix j - 1; rw [h]; ring)
        simp [R, this]
      · simp
  have hT : ∀ n : ℕ, ∀ i j, (T ^ n) i j = if i = j then χ (-(n * ix j)) else 0 := by
    intro n
    induction n with
    | zero => intro i j; simp [Matrix.one_apply]
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [ih]
        by_cases h : i = j
        · rw [if_pos h, if_pos h, T, if_pos rfl, ← χ_add]; congr 1; push_cast; ring
        · rw [if_neg h, if_neg h, zero_mul]
      · intro k _ hk; simp [T, hk]
      · simp
  have cast : ∀ t : ZMod 3, ((t.val : ℕ) : ZMod 3) = t := by decide
  rw [D, Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [hR, hT, cast, cast, if_pos rfl, smul_eq_mul]
    split_ifs
    · rw [one_mul, ← χ_add, sub_eq_add_neg, neg_mul_eq_neg_mul, ← neg_mul_eq_neg_mul]
    · simp
  · intro k _ hk; rw [hT]; simp [hk]
  · simp

theorem W_apply (x : GF27) (i j : Fin 3) :
    W x i j = if ix j = ix i + x.b then χ (q x - x.b * x.c - x.c * ix j) else 0 := by
  rw [W, Matrix.smul_apply, D_apply, smul_eq_mul]
  split_ifs
  · rw [← χ_add]; congr 1; ring
  · simp

theorem three3 : (3 : ZMod 3) = 0 := rfl
/-- The symplectic form [x, y] = b(x)c(y) - c(x)b(y). -/
def br (x y : GF27) : ZMod 3 := x.b * y.c - x.c * y.b

/-- Multiplication of two monomial matrices. -/
theorem mono_mul (b b' : ZMod 3) (f f' : Fin 3 → ℂ) (i j : Fin 3) (M N : Mat3)
    (hM : ∀ i j, M i j = if ix j = ix i + b then f j else 0)
    (hN : ∀ i j, N i j = if ix j = ix i + b' then f' j else 0) :
    (M * N) i j = if ix j = ix i + (b + b') then f (show Fin 3 from ix j - b') * f' j else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (show Fin 3 from ix j - b')]
  · have e : ix (show Fin 3 from (ix j - b' : ZMod 3)) = ix j - b' := rfl
    rw [hM, hN, e, sub_add_cancel, if_pos rfl]
    have : (ix j - b' = ix i + b) ↔ ix j = ix i + (b + b') := by rw [sub_eq_iff_eq_add, add_assoc]
    simp only [this]; split_ifs <;> simp
  · intro k _ hk
    have : ¬ ix j = ix k + b' := fun h => hk (show ix k = ix j - b' by rw [h]; ring)
    rw [hN, if_neg this, mul_zero]
  · simp

/-- (A.1): D_x D_y = ω^{[x,y]} D_{x+y}. -/
theorem D_mul (x y : GF27) : D x * D y = χ (br x y) • D (x + y) := by
  ext i j
  rw [mono_mul x.b y.b _ _ i j _ _ (fun i j => D_apply x i j) (fun i j => D_apply y i j),
    Matrix.smul_apply, D_apply, smul_eq_mul, add_b, add_c]
  split_ifs
  · rw [← χ_add, ← χ_add]; congr 1
    show _ - x.c * (ix j - y.b) + _ = _
    unfold br
    linear_combination (x.c * y.b) * three3
  · simp
theorem D_zero : D 0 = 1 := by simp [D]
theorem W_zero : W 0 = 1 := by simp [W, D_zero, q]

/-- W_{-x} = W_x*, and W_x is unitary. -/
theorem W_neg (x : GF27) : W (-x) = (W x).conjTranspose := by
  ext i j
  rw [Matrix.conjTranspose_apply, W_apply, W_apply]
  have h1 : (ix j = ix i + (-x).b) ↔ (ix i = ix j + x.b) := by
    rw [neg_b]; exact ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  simp only [h1]
  split_ifs with h
  · rw [RCLike.star_def, χ_conj]; congr 1
    rw [h]; simp only [q, neg_a, neg_b, neg_c]; linear_combination (-(x.b * x.c)) * three3
  · simp
theorem W_unitary (x : GF27) : W x * (W x).conjTranspose = 1 := by
  have h : W x * W (-x) = (χ (q x) * χ (q (-x)) * χ (br x (-x))) • D (x + -x) := by
    unfold W; rw [Matrix.smul_mul, Matrix.mul_smul, D_mul, smul_smul, smul_smul]
  rw [← W_neg, h, add_neg_cancel, D_zero, ← χ_add, ← χ_add]
  have : q x + q (-x) + br x (-x) = 0 := by simp only [q, br, neg_a, neg_b, neg_c]; ring
  rw [this]; simp

/-- The definition of the paper: W_x = ω^{q(x) - bc} R^b T^c. -/
theorem W_def (x : GF27) : W x = χ (q x - x.b * x.c) • (R ^ x.b.val * T ^ x.c.val) := by
  rw [W, D, smul_smul, ← χ_add, sub_eq_add_neg]

/-- (A.1): W_x W_y = ω^{q(x) + q(y) - q(x+y) + [x, y]} W_{x+y}. -/
theorem eq_A_1 (x y : GF27) : W x * W y = χ (q x + q y - q (x + y) + br x y) • W (x + y) := by
  unfold W
  rw [Matrix.smul_mul, Matrix.mul_smul, D_mul, smul_smul, smul_smul, smul_smul, ← χ_add, ← χ_add, ← χ_add]
  congr 2; ring

/-- W_x = I for the three points x of GF(3). -/
theorem W_GF3 (k : ZMod 3) : W ⟨k, 0, 0⟩ = 1 := by
  simp [W, D, q]

/-- The exponent in Lemma A.2: b(x d¹²) = q(x) + q(x+d) + q(x-d) + a(d)[x, d]. -/
theorem exponent_formula (x d : GF27) :
    (x * d ^ 12).b = q x + q (x + d) + q (x - d) + d.a * br x d := by
  rw [twelfth_power_formula, mul_b]
  simp only [q, br, add_a, add_b, add_c, sub_a, sub_b, sub_c]
  linear_combination (d.a ^ 2 * x.b + d.a * d.b * x.a - d.a * d.c * x.b - d.a * d.c * x.c - d.b ^ 2 * x.c
    - d.b * d.c * x.b - d.c ^ 2 * x.a + x.a ^ 2 * x.b - x.a * x.c ^ 2 - x.b ^ 2 * x.c) * three3

/-- LEMMA A.2.  φ(L) = ω^{Σ_{y ∈ L} q(y) + a(d)[x, d]}, where x is a point of the line L, d is a direction of L, and the sum
runs over the three points x, x+d, x-d of L. -/
theorem lemma_A_2 (x d : GF27) : φ x (x + d) = χ (q x + q (x + d) + q (x - d) + d.a * br x d) := by
  unfold φ; rw [eq_2_1, ← exponent_formula, add_sub_cancel_left]

/-- If a is constant on the line L = {x, y, z}, then ω^{q(x)+q(y)+q(z)} = φ(L) (Lemma A.2 with a(d) = 0). -/
theorem colour_in_plane (x y : GF27) (h : x.a = y.a) : col x y = q x + q y + q (-x - y) := by
  have e1 : x + (y - x) = y := by ring
  have e2 : x - (y - x) = -x - y := by linear_combination x * three
  rw [eq_2_1, exponent_formula, e1, e2, sub_a, h, sub_self, zero_mul, add_zero]

/-- The product of three of the matrices. -/
theorem W_triple (x y w : GF27) :
    W x * W y * W w = χ (q x + q y + q w + br x y + br (x + y) w) • D (x + y + w) := by
  unfold W
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, D_mul,
    Matrix.smul_mul, D_mul]
  simp only [smul_smul, ← χ_add]; congr 2; ring

theorem exponent_transversal (x y : GF27) (hx : x.a = 0) (hy : y.a = 1) :
    q x + q y + q (-x - y) + br x y = col x y := by
  have e1 : x + (y - x) = y := by ring
  have e2 : x - (y - x) = -x - y := by linear_combination x * three
  rw [eq_2_1, exponent_formula, e1, e2, sub_a, hx, hy]
  simp only [br, sub_b, sub_c]; ring

/-- If a(x), a(y), a(z) are 0, 1, -1, then W_x W_y W_z = φ(L) I (in the proof of Theorem A.4). -/
theorem W_transversal (x y : GF27) (hx : x.a = 0) (hy : y.a = 1) :
    W x * W y * W (-x - y) = φ x y • (1 : Mat3) := by
  rw [W_triple, show x + y + (-x - y) = 0 by ring, D_zero]
  have : br (x + y) (-x - y) = 0 := by simp only [br, add_b, add_c, sub_b, sub_c, neg_b, neg_c]; ring
  rw [this, add_zero, exponent_transversal x y hx hy]; rfl

/-- D_x has trace 0 unless (b, c) = (0, 0). -/
theorem D_trace (x : GF27) : (D x).trace = if x.b = 0 ∧ x.c = 0 then 3 else 0 := by
  rw [Matrix.trace_fin_three, D_apply, D_apply, D_apply]
  have v : ix 0 = 0 ∧ ix 1 = 1 ∧ ix 2 = 2 := ⟨rfl, rfl, rfl⟩
  have t : ∀ t s : ZMod 3, (s = s + t) ↔ t = 0 := by decide
  simp only [t, v.1, v.2.1, v.2.2]
  by_cases hb : x.b = 0
  · have h : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ t = 2 := by decide
    by_cases hc : x.c = 0
    · simp [hb, hc]; norm_num
    · rcases h _ hc with h | h
      · simp only [hb, h, show (-(0 * 1) - 1 * 0 : ZMod 3) = 0 from rfl, show (-(0 * 1) - 1 * 1 : ZMod 3) = 2 from rfl,
          show (-(0 * 1) - 1 * 2 : ZMod 3) = 1 from rfl, χ_zero, χ_one, χ_two, if_true]
        rw [if_neg (by decide)]; linear_combination ω_rel
      · simp only [hb, h, show (-(0 * 2) - 2 * 0 : ZMod 3) = 0 from rfl, show (-(0 * 2) - 2 * 1 : ZMod 3) = 1 from rfl,
          show (-(0 * 2) - 2 * 2 : ZMod 3) = 2 from rfl, χ_zero, χ_one, χ_two, if_true]
        rw [if_neg (by decide)]; linear_combination ω_rel
  · simp [hb]

/-! ## Lemma A.3 and the form -/

theorem sum_plane {M : Type*} [AddCommMonoid M] (k : ZMod 3) (f : GF27 → M) :
    ∑ x ∈ univ.filter (fun x : GF27 => x.a = k), f x = ∑ b : ZMod 3, ∑ c : ZMod 3, f ⟨k, b, c⟩ := by
  rw [← Finset.sum_product']
  refine (Finset.sum_bij (fun (s : ZMod 3 × ZMod 3) _ => (⟨k, s.1, s.2⟩ : GF27)) ?_ ?_ ?_ ?_).symm
  · intro s _; simp
  · rintro ⟨b, c⟩ _ ⟨b', c'⟩ _ h; simpa using h
  · rintro ⟨a, b, c⟩ h
    refine ⟨(b, c), by simp, ?_⟩
    simp only [Finset.mem_filter] at h; rw [h.2]
  · intro s _; rfl

theorem sum_by_planes {M : Type*} [AddCommMonoid M] (f : GF27 → M) :
    ∑ x, f x = ∑ k : ZMod 3, ∑ x ∈ univ.filter (fun x : GF27 => x.a = k), f x :=
  (Finset.sum_fiberwise _ _ _).symm

theorem sum3 {M : Type*} [AddCommMonoid M] (f : ZMod 3 → M) : ∑ k, f k = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- The sum Σ m_x W_x over the plane a = k. -/
noncomputable def planeMat (k : ZMod 3) (m : V) : Mat3 := ∑ x ∈ univ.filter (fun x : GF27 => x.a = k), m x • W x

theorem planeMat_apply (k : ZMod 3) (m : V) (i j : Fin 3) : planeMat k m i j =
    ∑ c : ZMod 3, χ (-((ix j - ix i) * c) - c * ix j) * (χ (q ⟨k, ix j - ix i, c⟩) * m ⟨k, ix j - ix i, c⟩) := by
  unfold planeMat
  rw [sum_plane, Matrix.sum_apply, Finset.sum_eq_single (ix j - ix i)]
  · rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.smul_apply, W_apply, if_pos (by ring), smul_eq_mul]
    simp only
    rw [show q ⟨k, ix j - ix i, c⟩ - (ix j - ix i) * c - c * ix j
      = (-((ix j - ix i) * c) - c * ix j) + q ⟨k, ix j - ix i, c⟩ by ring, χ_add]; ring
  · intro b _ hb
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Matrix.smul_apply, W_apply, if_neg (fun h => hb (by simp only at h; rw [h]; ring)), smul_zero]
  · simp

/-- The determinant of Σ n(b,c) D_x, in the nine variables n(b, c). -/
theorem det_nine (n : ZMod 3 → ZMod 3 → ℂ) (N : Mat3)
    (hN : ∀ i j, N i j = ∑ c : ZMod 3, χ (-((ix j - ix i) * c) - c * ix j) * n (ix j - ix i) c) :
    N.det = ∑ b : ZMod 3, ∑ c : ZMod 3, ∑ b' : ZMod 3, ∑ c' : ZMod 3,
      (if b = b' ∧ c = c' then 1 else -(1 / 2)) * n b c * n b' c' * n (-b - b') (-c - c') := by
  have v : ix 0 = 0 ∧ ix 1 = 1 ∧ ix 2 = 2 := ⟨rfl, rfl, rfl⟩
  have z : (0 - 0 : ZMod 3) = 0 ∧ (1 - 1 : ZMod 3) = 0 ∧ (2 - 2 : ZMod 3) = 0 ∧ (0 - 1 : ZMod 3) = 2 ∧ (0 - 2 : ZMod 3) = 1
    ∧ (1 - 0 : ZMod 3) = 1 ∧ (1 - 2 : ZMod 3) = 2 ∧ (2 - 0 : ZMod 3) = 2 ∧ (2 - 1 : ZMod 3) = 1
    ∧ (-0 : ZMod 3) = 0 ∧ (-1 : ZMod 3) = 2 ∧ (-2 : ZMod 3) = 1 ∧ (2 * 2 : ZMod 3) = 1
    ∧ (0 : ZMod 3) ≠ 1 ∧ (0 : ZMod 3) ≠ 2 ∧ (1 : ZMod 3) ≠ 0 ∧ (1 : ZMod 3) ≠ 2 ∧ (2 : ZMod 3) ≠ 0 ∧ (2 : ZMod 3) ≠ 1 := by
    decide
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, y1, y2, y3, y4, y5, y6⟩ := z
  simp only [Matrix.det_fin_three, hN, sum3, v, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, mul_zero, zero_mul,
    mul_one, one_mul, χ_zero, χ_one, χ_two, y1, y2, y3, y4, y5, y6, and_true, and_false, true_and, false_and,
    if_true, if_false]
  generalize n 0 0 = n00
  generalize n 0 1 = n01
  generalize n 0 2 = n02
  generalize n 1 0 = n10
  generalize n 1 1 = n11
  generalize n 1 2 = n12
  generalize n 2 0 = n20
  generalize n 2 1 = n21
  generalize n 2 2 = n22
  linear_combination (
    n00^2*n01 + n00^2*n02 + n00*n01^2*ω + n00*n01*n02*ω^2 - n00*n01*n02*ω + 3*n00*n01*n02 + n00*n02^2*ω -
    n00*n10*n21 - n00*n10*n22 - n00*n11*n20 - n00*n11*n21*ω^2 + n00*n11*n21*ω - n00*n11*n21 -
    2*n00*n11*n22*ω + 2*n00*n11*n22 - n00*n12*n20 - 2*n00*n12*n21*ω + 2*n00*n12*n21 - n00*n12*n22*ω^2 +
    n00*n12*n22*ω - n00*n12*n22 + n01^3*ω - n01^3 + n01^2*n02*ω^2 + n01*n02^2*ω^2 - n01*n10*n20 -
    n01*n10*n21*ω^2 + n01*n10*n21*ω - n01*n10*n21 - 2*n01*n10*n22*ω + 2*n01*n10*n22 - n01*n11*n20*ω^2 +
    n01*n11*n20*ω - n01*n11*n20 - n01*n11*n21*ω^4 + n01*n11*n21*ω^3 - 2*n01*n11*n21*ω + 2*n01*n11*n21 -
    n01*n11*n22*ω^3 + n01*n11*n22*ω - n01*n11*n22 - 2*n01*n12*n20*ω + 2*n01*n12*n20 - n01*n12*n21*ω^3 +
    n01*n12*n21*ω - n01*n12*n21 - n01*n12*n22*ω^3 + n01*n12*n22*ω - n01*n12*n22 + n02^3*ω - n02^3 -
    n02*n10*n20 - 2*n02*n10*n21*ω + 2*n02*n10*n21 - n02*n10*n22*ω^2 + n02*n10*n22*ω - n02*n10*n22 -
    2*n02*n11*n20*ω + 2*n02*n11*n20 - n02*n11*n21*ω^3 + n02*n11*n21*ω - n02*n11*n21 - n02*n11*n22*ω^3 +
    n02*n11*n22*ω - n02*n11*n22 - n02*n12*n20*ω^2 + n02*n12*n20*ω - n02*n12*n20 - n02*n12*n21*ω^3 +
    n02*n12*n21*ω - n02*n12*n21 - n02*n12*n22*ω^4 + n02*n12*n22*ω^3 - 2*n02*n12*n22*ω + 2*n02*n12*n22 +
    n10^2*n11 + n10^2*n12 + n10*n11^2*ω + n10*n11*n12*ω^2 - n10*n11*n12*ω + 3*n10*n11*n12 + n10*n12^2*ω +
    n11^3*ω - n11^3 + n11^2*n12*ω^2 + n11*n12^2*ω^2 + n12^3*ω - n12^3 + n20^2*n21 + n20^2*n22 + n20*n21^2*ω
    + n20*n21*n22*ω^2 - n20*n21*n22*ω + 3*n20*n21*n22 + n20*n22^2*ω + n21^3*ω - n21^3 + n21^2*n22*ω^2 +
    n21*n22^2*ω^2 + n22^3*ω - n22^3) * ω_rel

/-- The part of ⟨p, p, p⟩ with x, y in two given planes. -/
noncomputable def part (p : V) (k k' : ZMod 3) : ℂ :=
  ∑ x ∈ univ.filter (fun x : GF27 => x.a = k), ∑ y ∈ univ.filter (fun y : GF27 => y.a = k'),
    (if x = y then 1 else -(1 / 2) * φ x y) * p x * p y * p (-x - y)

/-- LEMMA A.3.  For a plane P_k and complex numbers m_x,
det(Σ_{x ∈ P_k} m_x W_x) = Σ m_x³ - 3 Σ_{lines L ⊂ P_k} φ(L) m_x m_y m_z.
The right side is written as a double sum over x and y in P_k, with z = -x-y: each line occurs 6 times, with
coefficient -½φ(L). -/
theorem lemma_A_3 (p : V) (k : ZMod 3) : (planeMat k p).det = part p k k := by
  rw [det_nine (fun b c => χ (q ⟨k, b, c⟩) * p ⟨k, b, c⟩) _ (planeMat_apply k p)]
  unfold part
  rw [sum_plane]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [sum_plane]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun c' _ => ?_
  have hk : -k - k = k := by linear_combination -k * three3
  have hz : (-⟨k, b, c⟩ - ⟨k, b', c'⟩ : GF27) = ⟨k, -b - b', -c - c'⟩ := by
    ext
    · simp [hk]
    · simp
    · simp
  have hl := colour_in_plane ⟨k, b, c⟩ ⟨k, b', c'⟩ rfl
  have he : (⟨k, b, c⟩ : GF27) = ⟨k, b', c'⟩ ↔ b = b' ∧ c = c' := by simp
  rw [hz] at hl ⊢
  simp only [he, φ, hl, χ_add]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    have e1 : -b - b = b := by linear_combination -b * three3
    have e2 : -c - c = c := by linear_combination -c * three3
    rw [e1, e2]; linear_combination p ⟨k, b, c⟩ ^ 3 * χ_cubed (q ⟨k, b, c⟩)
  · ring

theorem part_comm (p : V) (k k' : ZMod 3) : part p k k' = part p k' k := by
  unfold part
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [φ, col_comm y x, eq_comm (a := y) (b := x), show -y - x = -x - y by ring]; ring
theorem part_third (p : V) (k k' : ZMod 3) (h : k ≠ k') : part p k k' = part p k (-k - k') := by
  unfold part
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx := (Finset.mem_filter.1 hx).2
  refine Finset.sum_bij (fun y _ => -x - y) ?_ ?_ ?_ ?_
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_a, neg_a] at hy ⊢; rw [hx, hy]
  · intro y _ y' _ h; linear_combination -h
  · intro y hy
    refine ⟨-x - y, ?_, by ring⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_a, neg_a] at hy ⊢; rw [hx, hy]; ring
  · intro y hy
    have hy := (Finset.mem_filter.1 hy).2
    have n1 : x ≠ y := fun h' => h (by rw [← hx, ← hy, h'])
    rw [if_neg n1, if_neg (Ne.symm ((point_or_line x y).2 n1).1), show -x - (-x - y) = y by ring]
    simp only [φ, col_third]; ring

/-- The lines that meet all three planes: -tr(A B B') with A, B, B' on the planes a = 0, 1, -1. -/
theorem transversal (p : V) : (planeMat 0 p * planeMat 1 p * planeMat 2 p).trace = -6 * part p 0 1 := by
  have h1 : (planeMat 0 p * planeMat 1 p * planeMat 2 p).trace =
      ∑ x ∈ univ.filter (fun x : GF27 => x.a = 0), ∑ y ∈ univ.filter (fun x : GF27 => x.a = 1),
        ∑ w ∈ univ.filter (fun x : GF27 => x.a = 2), p x * p y * p w * (W x * W y * W w).trace := by
    unfold planeMat
    rw [Finset.sum_mul_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.trace_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  rw [h1]
  unfold part
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hx := (Finset.mem_filter.1 hx).2
  have hy := (Finset.mem_filter.1 hy).2
  rw [Finset.sum_eq_single (-x - y)]
  · have n1 : x ≠ y := fun h => by rw [h, hy] at hx; exact absurd hx (by decide)
    rw [W_transversal x y hx hy, if_neg n1, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    simp only [Fintype.card_fin]; push_cast; ring
  · intro w hw hne
    have hw := (Finset.mem_filter.1 hw).2
    rw [W_triple, Matrix.trace_smul, D_trace, if_neg, smul_zero, mul_zero]
    rintro ⟨hb, hc⟩
    apply hne
    have : x + y + w = 0 := by
      ext
      · simp only [add_a, hx, hy, hw]; rfl
      · exact hb
      · exact hc
    linear_combination this
  · intro h
    exfalso; apply h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_a, neg_a, hx, hy]; rfl

/-- THEOREM A.4, the cubic form: ⟨p, p, p⟩ = det A + det B + det B' - tr(A B B'), where A, B, B' are the sums
of a_x W_x over the planes a = 0, 1, -1.  This holds for all p ∈ V. -/
theorem cubic_form (p : V) : ⟪p, p, p⟫ = (planeMat 0 p).det + (planeMat 1 p).det + (planeMat 2 p).det
    - (planeMat 0 p * planeMat 1 p * planeMat 2 p).trace := by
  have h : ⟪p, p, p⟫ = ∑ k : ZMod 3, ∑ k' : ZMod 3, part p k k' := by
    rw [form_double, sum_by_planes]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold part
    refine Eq.trans ?_ Finset.sum_comm
    exact Finset.sum_congr rfl fun x _ => sum_by_planes (fun y =>
      (if x = y then 1 else -(1 / 2) * φ x y) * p x * p y * p (-x - y))
  have a1 : part p 0 2 = part p 0 1 := (part_third p 0 1 (by decide)).symm
  have a2 : part p 1 2 = part p 1 0 := (part_third p 1 0 (by decide)).symm
  rw [h, lemma_A_3, lemma_A_3, lemma_A_3, transversal]
  simp only [sum3]
  rw [part_comm p 2 0, part_comm p 2 1, a1, a2, part_comm p 1 0]; ring

/-! ## A.3 The isomorphism -/

/-- The map p ↦ (A, B, B') is a linear bijection from V to triples of complex matrices. -/
noncomputable def triple : V →ₗ[ℂ] Mat3 × Mat3 × Mat3 where
  toFun p := (planeMat 0 p, planeMat 1 p, planeMat 2 p)
  map_add' p q := by simp [planeMat, add_smul, Finset.sum_add_distrib]
  map_smul' c p := by simp [planeMat, mul_smul, Finset.smul_sum]

/-- The coefficient of p at x is ⅓ tr(W_x* M), where M is the matrix of the plane that contains x. -/
theorem coefficient (p : V) (x : GF27) : (W (-x) * planeMat x.a p).trace = 3 * p x := by
  unfold planeMat
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single x]
  · have : W (-x) * W x = 1 := by
      have := W_unitary (-x); rwa [← W_neg, neg_neg] at this
    rw [Matrix.mul_smul, Matrix.trace_smul, this, Matrix.trace_one]; simp; ring
  · intro y hy hne
    have hy := (Finset.mem_filter.1 hy).2
    have : W (-x) * W y = (χ (q (-x)) * χ (q y) * χ (br (-x) y)) • D (-x + y) := by
      unfold W; rw [Matrix.smul_mul, Matrix.mul_smul, D_mul, smul_smul, smul_smul]
    rw [Matrix.mul_smul, Matrix.trace_smul, this, Matrix.trace_smul, D_trace, if_neg, smul_zero, smul_zero]
    rintro ⟨hb, hc⟩
    apply hne
    have h0 : -x + y = 0 := by
      ext
      · simp only [add_a, neg_a, hy, neg_add_cancel]; rfl
      · exact hb
      · exact hc
    linear_combination h0
  · simp

theorem triple_injective : Function.Injective triple := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have h0 : planeMat 0 p = 0 := congrArg (fun t => t.1) hp
  have h1 : planeMat 1 p = 0 := congrArg (fun t => t.2.1) hp
  have h2 : planeMat 2 p = 0 := congrArg (fun t => t.2.2) hp
  have h : ∀ k : ZMod 3, planeMat k p = 0 := by
    intro k
    have : ∀ k : ZMod 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases this k with rfl | rfl | rfl <;> assumption
  funext x
  have := coefficient p x
  rw [h, Matrix.mul_zero, Matrix.trace_zero] at this
  simpa using this.symm
theorem triple_surjective : Function.Surjective triple := by
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 triple_injective
  simp [Module.finrank_prod, Module.finrank_matrix, card_GF27]

/-- Replacing p by st p exchanges the planes ±1 and takes conjugate transposes. -/
theorem planeMat_st (k : ZMod 3) (p : V) : planeMat k (st p) = (planeMat (-k) p).conjTranspose := by
  unfold planeMat
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_bij (fun x _ => -x) ?_ ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_a] at hx ⊢; rw [hx]
  · intro x _ y _ h; exact neg_injective h
  · intro y hy
    refine ⟨-y, ?_, neg_neg y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, neg_a] at hy ⊢; rw [hy, neg_neg]
  · intro x _
    rw [Matrix.conjTranspose_smul, ← W_neg, neg_neg]; rfl

/-- The map Φ(p) = (A, B), written as an octonionic matrix. -/
noncomputable def Φ (p : V) : MatO := toO (planeMat 0 p) (planeMat 1 p)

theorem A_herm {p : V} (hp : p ∈ J) : (planeMat 0 p).conjTranspose = planeMat 0 p := by
  have := planeMat_st 0 p; rw [st_eq hp, neg_zero] at this; exact this.symm
theorem B_star {p : V} (hp : p ∈ J) : planeMat 2 p = (planeMat 1 p).conjTranspose := by
  have := planeMat_st 2 p; rw [st_eq hp] at this; exact this
theorem Φ_mem {p : V} (hp : p ∈ J) : Φ p ∈ HermO := toO_mem _ _ (A_herm hp)

/-- THEOREM A.4: ⟨p, p, p⟩ is the octonionic determinant of Φ(p). -/
theorem det_Φ {p : V} (hp : p ∈ J) : detO (Φ p) = ⟪p, p, p⟫ := by
  unfold Φ; rw [lemma_A_1 _ _ (A_herm hp), cubic_form, B_star hp]

theorem Φ_add (p q : V) : Φ (p + q) = Φ p + Φ q := by
  unfold Φ; rw [toO_add]; simp [planeMat, add_smul, Finset.sum_add_distrib]
theorem Φ_smul (c : ℝ) (p : V) : Φ (c • p) = c • Φ p := by
  unfold Φ; rw [toO_smul]
  have : c • p = (c : ℂ) • p := by funext x; simp
  simp [this, planeMat, mul_smul, Finset.smul_sum]
theorem Φ_e0 : Φ (e 0) = 1 := by
  have h0 : planeMat 0 (e 0) = 1 := by
    unfold planeMat; rw [Finset.sum_eq_single 0]
    · simp [e, W_zero]
    · intro y _ hy; simp [e, hy]
    · simp
  have h1 : planeMat 1 (e 0) = 0 := by
    unfold planeMat
    refine Finset.sum_eq_zero fun x hx => ?_
    have : x ≠ 0 := by rintro rfl; simp at hx
    simp [e, this]
  unfold Φ; rw [h0, h1]
  ext1 i j
  fin_cases i <;> fin_cases j <;> apply Oct.ext4 <;> simp

/-- Φ carries the trilinear form to the trilinear form of the octonionic determinant. -/
theorem form_Φ {p q r : V} (hp : p ∈ J) (hq : q ∈ J) (hr : r ∈ J) : formO (Φ p) (Φ q) (Φ r) = ⟪p, q, r⟫ := by
  have a1 : ∀ p p' q r : V, ⟪p + p', q, r⟫ = ⟪p, q, r⟫ + ⟪p', q, r⟫ := fun p p' q r => by
    simp only [form, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  have a2 : ∀ p q q' r : V, ⟪p, q + q', r⟫ = ⟪p, q, r⟫ + ⟪p, q', r⟫ := fun p q q' r => by
    rw [← form_swap p (q + q'), a1, form_swap p q, form_swap p q']
  unfold formO
  simp only [← Φ_add]
  rw [det_Φ (J.add_mem (J.add_mem hp hq) hr), det_Φ (J.add_mem hp hq), det_Φ (J.add_mem hp hr),
    det_Φ (J.add_mem hq hr), det_Φ hp, det_Φ hq, det_Φ hr]
  simp only [a1, a2, form_add]
  have s1 : ∀ x y w, ⟪y, x, w⟫ = ⟪x, y, w⟫ := fun x y w => form_swap x y w
  have s2 : ∀ x y w, ⟪x, w, y⟫ = ⟪x, y, w⟫ := fun x y w => form_rot x y w
  have e1 : ⟪q, p, r⟫ = ⟪p, q, r⟫ := s1 _ _ _
  have e2 : ⟪p, r, q⟫ = ⟪p, q, r⟫ := s2 _ _ _
  have e3 : ⟪q, r, p⟫ = ⟪p, q, r⟫ := by rw [s2, s1]
  have e4 : ⟪r, p, q⟫ = ⟪p, q, r⟫ := by rw [s1, s2]
  have e5 : ⟪r, q, p⟫ = ⟪p, q, r⟫ := by rw [s1, s2, s1]
  have f1 : ∀ x y, ⟪x, y, x⟫ = ⟪x, x, y⟫ := fun x y => s2 _ _ _
  have f2 : ∀ x y, ⟪y, x, x⟫ = ⟪x, x, y⟫ := fun x y => by rw [s1, s2]
  rw [e1, e2, e3, e4, e5, f1 p q, f2 p q, f1 p r, f2 p r, f1 q p, f2 q p, f1 q r, f2 q r, f1 r p, f2 r p,
    f1 r q, f2 r q]
  ring

theorem trO_eq {M : MatO} (hM : M ∈ HermO) : trO M = 3 * formO M 1 1 := by
  obtain ⟨a, o, rfl, -⟩ := exists_H hM
  have := formO_H a 1 1 o 0 0
  rw [← one_H] at this
  have h2 : 3 * formO (H a o) 1 1 = (1 / 2) * (6 * formO (H a o) 1 1) := by ring
  rw [h2, this]
  simp [trO, H_00, H_11, H_22, bl, tp, Fin.sum_univ_three]; ring
theorem tr_Φ {p : V} (hp : p ∈ J) : trO (Φ p) = tr p := by
  rw [trO_eq (Φ_mem hp), ← Φ_e0, form_Φ hp e0_mem e0_mem]; rfl
theorem ip_Φ {p q : V} (hp : p ∈ J) (hq : q ∈ J) : ipO (Φ p) (Φ q) = ⟪p, q⟫ := by
  rw [ipO_eq (Φ_mem hp) (Φ_mem hq), tr_Φ hp, tr_Φ hq, ← Φ_e0, form_Φ hp hq e0_mem]; rfl

theorem Φ_injective {p q : V} (hp : p ∈ J) (hq : q ∈ J) (h : Φ p = Φ q) : p = q := by
  by_contra hne
  have hd : p - q ∈ J := J.sub_mem hp hq
  have h0 : Φ (p - q) = 0 := by
    have := Φ_add (p - q) q; rw [sub_add_cancel, h] at this
    exact (add_eq_right.1 this.symm)
  have h1 := ip_pos hd (sub_ne_zero.2 hne)
  rw [← ip_Φ hd hd, h0] at h1
  have z0 : (0 : Oct) * 0 = 0 := by apply Oct.ext4 <;> simp
  simp [ipO, trO, jord, Matrix.mul_apply, z0] at h1
theorem Φ_surjective {M : MatO} (hM : M ∈ HermO) : ∃ p ∈ J, Φ p = M := by
  obtain ⟨p, hp⟩ := triple_surjective (partA M, partB M, (partB M).conjTranspose)
  have h0 : planeMat 0 p = partA M := congrArg (fun t => t.1) hp
  have h1 : planeMat 1 p = partB M := congrArg (fun t => t.2.1) hp
  have h2 : planeMat 2 p = (partB M).conjTranspose := congrArg (fun t => t.2.2) hp
  refine ⟨p, mem_of_st (triple_injective ?_), ?_⟩
  · have g0 := planeMat_st 0 p
    have g1 := planeMat_st 1 p
    have g2 := planeMat_st 2 p
    rw [neg_zero, h0, partA_herm hM] at g0
    rw [show (-1 : ZMod 3) = 2 from rfl, h2, Matrix.conjTranspose_conjTranspose] at g1
    rw [show (-2 : ZMod 3) = 1 from rfl, h1] at g2
    rw [hp]; exact Prod.ext g0 (Prod.ext g1 g2)
  · unfold Φ; rw [h0, h1, toO_parts hM]

/-- Φ is a homomorphism for the product of J and the symmetrised product ½(MN + NM) of octonionic matrices. -/
theorem Φ_mul {p q : V} (hp : p ∈ J) (hq : q ∈ J) : Φ (p ⊙ q) = jord (Φ p) (Φ q) := by
  have hm := mul_mem_J hp hq
  have hj := jord_mem (Φ_mem hp) (Φ_mem hq)
  obtain ⟨s, hs, hs'⟩ := Φ_surjective hj
  have key : ∀ r ∈ J, ⟪p ⊙ q, r⟫ = ⟪s, r⟫ := fun r hr => by
    rw [eq_3_2, ← ip_Φ hs hr, hs', freudenthal (Φ_mem hp) (Φ_mem hq) (Φ_mem hr), form_Φ hp hq hr, ip_Φ hq hr,
      ip_Φ hp hr, ip_Φ hp hq, tr_Φ hp, tr_Φ hq, tr_Φ hr]
  have hd : p ⊙ q - s ∈ J := J.sub_mem hm hs
  have : p ⊙ q = s := by
    by_contra hne
    have h1 := ip_pos hd (sub_ne_zero.2 hne)
    rw [ip_sub, key _ hd, sub_self] at h1; simp at h1
  rw [this, hs']

/-- THEOREM A.4.  Φ is an isomorphism of real algebras from J (with the product defined by (3.2)) onto the
algebra Herm(3, O) of hermitian 3 × 3 octonionic matrices with the product ½(MN + NM). It maps e₀ to 1, and it
carries ⟨p, p, p⟩ to the octonionic determinant. -/
theorem theorem_A_4 : ∃ F : J ≃ₗ[ℝ] HermO, (∀ p : J, (F p : MatO) = Φ p) ∧
    (∀ p q r : J, (r : V) = p ⊙ q → (F r : MatO) = jord (F p) (F q)) ∧
    (∀ p : J, (p : V) = e 0 → (F p : MatO) = 1) ∧
    (∀ p : J, detO (F p) = ⟪p, p, p⟫) := by
  let L : J →ₗ[ℝ] HermO :=
    { toFun := fun p => ⟨Φ p, Φ_mem p.2⟩
      map_add' := fun p q => Subtype.ext (Φ_add p q)
      map_smul' := fun c p => Subtype.ext (Φ_smul c p) }
  have hL : Function.Bijective L :=
    ⟨fun p q h => Subtype.ext (Φ_injective p.2 q.2 (congrArg Subtype.val h)),
     fun M => by obtain ⟨p, hp, h⟩ := Φ_surjective M.2; exact ⟨⟨p, hp⟩, Subtype.ext h⟩⟩
  refine ⟨LinearEquiv.ofBijective L hL, fun p => rfl, ?_, ?_, fun p => det_Φ p.2⟩
  · intro p q r h
    show Φ r = jord (Φ p) (Φ q)
    rw [h, Φ_mul p.2 q.2]
  · intro p h
    show Φ p = 1
    rw [h, Φ_e0]

/-! # The two designs as sets of octonionic matrices

Finally, the two designs are stated for 3 × 3 matrices over the octonions, without reference to J. -/

/-- A point of the Cayley plane: a hermitian 3 × 3 octonionic matrix M with M² = M and trace 1. -/
def IsCayleyPoint (M : MatO) : Prop := M.conjTranspose = M ∧ M * M = M ∧ trO M = 1

theorem jord_self (M : MatO) : jord M M = M * M := by
  unfold jord; rw [← two_smul ℝ (M * M), smul_smul]; norm_num

/-- Φ carries the points of J to points of the Cayley plane, and conversely. -/
theorem point_Φ {p : V} (hp : p ∈ J) : IsCayleyPoint (Φ p) ↔ IsPoint p := by
  unfold IsCayleyPoint IsPoint
  rw [← mem_HermO, ← jord_self, ← Φ_mul hp hp, tr_Φ hp]
  exact ⟨fun h => ⟨hp, Φ_injective (mul_mem_J hp hp) hp h.2.1, h.2.2⟩, fun h => ⟨Φ_mem hp, by rw [h.2.1], h.2.2⟩⟩

/-- A set of points of J passes the test for 2-designs exactly when its image in Herm(3, O) does. -/
theorem test_Φ (X : Finset V) (hX : ∀ p ∈ X, p ∈ J) :
    (by classical exact TwoDesignTest ipO (X.image Φ)) ↔ TwoDesignTest ip X := by
  classical
  have inj : Set.InjOn Φ (X : Set V) := fun p hp q hq h => Φ_injective (hX p hp) (hX q hq) h
  have : ∀ Q : ℂ → ℂ, ∑ M ∈ X.image Φ, ∑ N ∈ X.image Φ, Q (ipO M N) = ∑ p ∈ X, ∑ q ∈ X, Q ⟪p, q⟫ := fun Q => by
    rw [Finset.sum_image inj]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.sum_image inj]
    exact Finset.sum_congr rfl fun q hq => by rw [ip_Φ (hX p hp) (hX q hq)]
  unfold TwoDesignTest; rw [this, this]

/-- THEOREM 4.6 for octonionic matrices: 27 points of the Cayley plane with pairwise inner products 4/13, which pass the
test for 2-designs.  The set is the image of {P_v}, for any of the three cube roots z of (5 - 3√-3)/9126. -/
theorem tight_design {z : ℂ} (hz : z ^ 3 = z3) : ∃ X : Finset MatO, (∀ M, M ∈ X ↔ ∃ v, M = Φ (P z v)) ∧
    X.card = 27 ∧ (∀ M ∈ X, IsCayleyPoint M) ∧ (∀ M ∈ X, ∀ N ∈ X, M ≠ N → ipO M N = 4 / 13) ∧
    TwoDesignTest ipO X := by
  classical
  obtain ⟨hpt, hin, hcard, htest⟩ := theorem_4_6 hz
  have hJ : ∀ p ∈ design27 z, p ∈ J := fun p hp => by
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hp; exact (hpt v).1
  have hmem : ∀ M, M ∈ (design27 z).image Φ ↔ ∃ v, M = Φ (P z v) := fun M => by
    simp only [design27, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, ⟨v, hv⟩, hp⟩; exact ⟨v, by rw [← hp, ← hv]⟩
    · rintro ⟨v, hv⟩; exact ⟨P z v, ⟨v, rfl⟩, hv.symm⟩
  have inj : Set.InjOn Φ (design27 z : Set V) := fun p hp q hq h => Φ_injective (hJ p hp) (hJ q hq) h
  refine ⟨(design27 z).image Φ, hmem, (Finset.card_image_of_injOn inj).trans hcard, ?_, ?_, (test_Φ _ hJ).2 htest⟩
  · intro M hM
    obtain ⟨v, rfl⟩ := (hmem M).1 hM
    exact (point_Φ (hpt v).1).2 (hpt v)
  · intro M hM N hN h
    obtain ⟨u, rfl⟩ := (hmem M).1 hM
    obtain ⟨v, rfl⟩ := (hmem N).1 hN
    rw [ip_Φ (hpt u).1 (hpt v).1, hin u v fun e => h (by rw [e])]

/-- The main result without reference to GF(27): there are 27 points of the Cayley plane with pairwise inner products
4/13, and they pass the test for 2-designs. -/
theorem main_theorem : ∃ X : Finset MatO, X.card = 27 ∧ (∀ M ∈ X, IsCayleyPoint M) ∧
    (∀ M ∈ X, ∀ N ∈ X, M ≠ N → ipO M N = 4 / 13) ∧ TwoDesignTest ipO X := by
  obtain ⟨z, hz⟩ := exists_z
  obtain ⟨X, _, h⟩ := tight_design hz
  exact ⟨X, h⟩

/-- SECTION 4.3 for octonionic matrices: 39 points of the Cayley plane in 13 orthogonal triples, one for each nonzero
square d.  Points in different triples have inner product 1/3, and the 39 points pass the test for 2-designs. -/
theorem warm_up_theorem : ∃ X : Finset MatO, (∀ M, M ∈ X ↔ ∃ k d, Sq d ∧ M = Φ (E k d)) ∧
    X.card = 39 ∧ (∀ M ∈ X, IsCayleyPoint M) ∧
    (∀ j k c d, Sq c → Sq d → ipO (Φ (E j c)) (Φ (E k d)) = if c = d then (if j = k then 1 else 0) else 1 / 3) ∧
    TwoDesignTest ipO X := by
  classical
  have hmem : ∀ M, M ∈ design39.image Φ ↔ ∃ k d, Sq d ∧ M = Φ (E k d) := fun M => by
    simp only [design39, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, ⟨⟨k, d⟩, hd, hv⟩, hp⟩; exact ⟨k, d, hd, by rw [← hp, ← hv]⟩
    · rintro ⟨k, d, hd, hv⟩; exact ⟨E k d, ⟨(k, d), hd, rfl⟩, hv.symm⟩
  have hJ : ∀ p ∈ design39, p ∈ J := fun p hp => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hp; exact E_mem _ _
  refine ⟨design39.image Φ, hmem, ?_, ?_, ?_, (test_Φ _ hJ).2 design39_test⟩
  · rw [Finset.card_image_of_injOn fun p hp q hq h => Φ_injective (hJ p hp) (hJ q hq) h, card_design39]
  · intro M hM
    obtain ⟨k, d, hd, rfl⟩ := (hmem M).1 hM
    exact (point_Φ (E_mem k d)).2 (lemma_4_3 k d ((Sq_iff d).1 hd).1)
  · intro j k c d hc hd
    rw [ip_Φ (E_mem j c) (E_mem k d), E_inner j k c d hc hd]

/-! # Axioms used -/

#print axioms trace_formula
#print axioms τ_preserves
#print axioms automorphism
#print axioms eq_3_3
#print axioms eq_3_4
#print axioms lemma_4_1
#print axioms lemma_4_2_one
#print axioms lemma_4_2_two
#print axioms lemma_4_4
#print axioms prop_4_5
#print axioms theorem_4_6
#print axioms lemma_A_1
#print axioms lemma_A_2
#print axioms lemma_A_3
#print axioms eq_A_1
#print axioms theorem_A_4
#print axioms freudenthal
#print axioms tight_design
#print axioms main_theorem
#print axioms warm_up_theorem

end CayleySimplex
