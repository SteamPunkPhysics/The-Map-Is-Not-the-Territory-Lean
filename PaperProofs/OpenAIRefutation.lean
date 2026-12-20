module

/-
Formal specification audit of OpenAI's November 24, 2026 matrix multiplication lower-bound
manuscript (`omega_F = 9/4` over every field) versus its Lean 4 / Mathlib formalization
(`PaperProofs.OpenAIRefutation`, 100% original MIT clean-room code, 16 public theorems,
0 `sorry`, 0 `native_decide`, 0 custom axioms).

Formalized boundary theorems:
  1. Vanishing-ideal obstruction to ground-field regular-point division-elimination
     argument over every finite field `F` (`finiteField_pow_card_sub_self_ne_zero`,
     `finiteField_pow_card_sub_self_eval_zero`, `lemma24_no_regular_point_over_finiteField`,
     `lemma24_valid_rational_identity_no_ground_eval`).
  2. Counterexample to extension-field rank transfer on the `2 × 2 × 2` `𝔽_4 / 𝔽_2`
     multiplication tensor: bilinear rank is `3` over `𝔽_2` (`¬ rank ≤ 2`) while dropping to `2`
     over the quadratic field extension `F4 ≅ 𝔽_4` (`f4MulTensor_no_rank2_over_f2`,
     `f4MulTensor_rank3_over_f2`, `f4MulTensor_rank2_over_f4`,
     `extension_rank_bound_does_not_transfer_to_groundField`).
  3. Unbounded cost gap between printed Lemma 2.4's nonscalar multiplication/division metric and
     a total product-and-quotient step count that charges scalar multiplications `+1`
     (`scalarMulChain_printedNonscalarCost_zero`,
     `scalarMulChain_leanProductQuotientCount_eq`,
     `unbounded_gap_printedNonscalar_vs_leanProductQuotientCount`).
  4. Ground-field Zariski-closure discreteness and collapse of naive ground-field geometric border
     rank to exact rank over every finite field, plus separation between pointwise matrix-product
     agreement on `F^(2 s^2)` and formal polynomial identity in `MvPolynomial`
     (`finiteField_every_subset_zariskiClosed_over_groundField`,
     `finiteField_groundField_borderRank_collapses_to_rank`,
     `pointwise_matrixMul_without_formalCorrect_over_finiteField`).
-/
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic

@[expose] public section

namespace PaperProofs.OpenAIRefutation

open scoped BigOperators

/-! ## Part 1: Finite-Field Vanishing-Ideal Obstruction to Ground-Field Evaluation -/

private theorem mvPoly_X_pow_eq_monomial {R I : Type*} [CommSemiring R] (v : I) (n : ℕ) :
    (MvPolynomial.X v : MvPolynomial I R) ^ n =
      MvPolynomial.monomial (Finsupp.single v n) (1 : R) := by
  induction n with
  | zero => simp [MvPolynomial.monomial_zero']
  | succ n ih =>
    rw [pow_succ, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, Finsupp.single_add]

/-- **Nonzero Formal Vanishing Binomial Over Every Finite Field
(`finiteField_pow_card_sub_self_ne_zero`):**
Over every finite field `F`, `X_v^|F| - X_v ≠ 0` as a formal multivariate polynomial in
`MvPolynomial I F`. -/
theorem finiteField_pow_card_sub_self_ne_zero {F I : Type*}
    [Field F] [Fintype F] [DecidableEq I] (v : I) :
    ((MvPolynomial.X v : MvPolynomial I F) ^ Fintype.card F - MvPolynomial.X v) ≠ 0 := by
  intro hzero
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  let m : I →₀ ℕ := Finsupp.single v (Fintype.card F)
  have hm_ne : Finsupp.single v 1 ≠ m := by
    intro heq
    have hv := congrArg (fun f : I →₀ ℕ => f v) heq
    simp only [m, Finsupp.single_eq_same] at hv
    omega
  rw [sub_eq_zero, mvPoly_X_pow_eq_monomial, MvPolynomial.X,
    MvPolynomial.monomial_left_inj one_ne_zero] at hzero
  exact hm_ne hzero.symm

/-- **Identical Pointwise Vanishing on `F^I` (`finiteField_pow_card_sub_self_eval_zero`):**
Over every finite field `F`, `X_v^|F| - X_v` evaluates to `0` at every ground-field point
`a : I → F`. -/
theorem finiteField_pow_card_sub_self_eval_zero {F I : Type*}
    [Field F] [Fintype F] (v : I) (a : I → F) :
    MvPolynomial.eval a
      ((MvPolynomial.X v : MvPolynomial I F) ^ Fintype.card F - MvPolynomial.X v) = 0 := by
  simp [map_sub, map_pow, FiniteField.pow_card]

/-- Variable index type `(Fin s × Fin s) ⊕ (Fin s × Fin s)` for the `2 s^2` matrix entries
`(A_{i, k}, B_{k, j})` of an `s × s` matrix multiplication problem. -/
abbrev MatrixPairVar (s : ℕ) := (Fin s × Fin s) ⊕ (Fin s × Fin s)

/-- Formal matrix-product entry polynomial `∑_k A_{i, k} B_{k, j}` in `MvPolynomial (MatrixPairVar s) F`. -/
noncomputable def matMulEntryPoly {F : Type*} [CommSemiring F] (s : ℕ) (i j : Fin s) :
    MvPolynomial (MatrixPairVar s) F :=
  ∑ k : Fin s, MvPolynomial.X (Sum.inl (i, k)) * MvPolynomial.X (Sum.inr (k, j))

/-- **Obstruction to Guaranteeing Ground-Field Regular Points for Formal Division Circuits Over Finite Fields
(`lemma24_no_regular_point_over_finiteField`):**
Over every finite field `F` and matrix order `s > 0`, there exists a nonzero denominator
polynomial `D ∈ MvPolynomial (MatrixPairVar s) F` (`D ≠ 0`) that vanishes at every ground-field
matrix pair `a : MatrixPairVar s → F`, so regular ground-field evaluation points `a ∈ F^(2 s^2)`
with `D(a) ≠ 0` cannot be guaranteed for arbitrary formal division circuits over `F`. -/
theorem lemma24_no_regular_point_over_finiteField (F : Type*) [Field F] [Fintype F]
    {s : ℕ} (hs : 0 < s) :
    ∃ D : MvPolynomial (MatrixPairVar s) F,
      D ≠ 0 ∧ ¬ ∃ a : MatrixPairVar s → F, MvPolynomial.eval a D ≠ 0 := by
  let v₀ : MatrixPairVar s := Sum.inl (⟨0, hs⟩, ⟨0, hs⟩)
  refine ⟨(MvPolynomial.X v₀) ^ Fintype.card F - MvPolynomial.X v₀,
    finiteField_pow_card_sub_self_ne_zero v₀, ?_⟩
  rintro ⟨a, ha⟩
  exact ha (finiteField_pow_card_sub_self_eval_zero v₀ a)

/-- **Valid Formal Rational Matrix-Entry Quotient With Zero Ground-Field Domain
(`lemma24_valid_rational_identity_no_ground_eval`):**
Over every finite field `F` (`s > 0`), for every target entry `(i, j)`, there exists a formal
numerator-denominator pair `(P, D)` with `D ≠ 0` and `P = D * matMulEntryPoly s i j` identically
in the fraction field `Frac(MvPolynomial (MatrixPairVar s) F)` (`P / D = (A B)_{i, j}`), yet
`D(a) = 0` at every ground-field assignment `a : MatrixPairVar s → F`. -/
theorem lemma24_valid_rational_identity_no_ground_eval (F : Type*) [Field F] [Fintype F]
    {s : ℕ} (hs : 0 < s) (i j : Fin s) :
    ∃ P D : MvPolynomial (MatrixPairVar s) F,
      D ≠ 0 ∧
      P = D * matMulEntryPoly s i j ∧
      ∀ a : MatrixPairVar s → F, MvPolynomial.eval a D = 0 := by
  let v₀ : MatrixPairVar s := Sum.inl (⟨0, hs⟩, ⟨0, hs⟩)
  let D : MvPolynomial (MatrixPairVar s) F :=
    (MvPolynomial.X v₀) ^ Fintype.card F - MvPolynomial.X v₀
  exact ⟨D * matMulEntryPoly s i j, D, finiteField_pow_card_sub_self_ne_zero v₀, rfl,
    finiteField_pow_card_sub_self_eval_zero v₀⟩

/-! ## Part 2: Non-Transfer of Extension-Field Bilinear Rank (`𝔽_4` vs. `𝔽_2`) -/

/-- The `2 × 2 × 2` bilinear multiplication map of `𝔽_2[ω] / (ω^2 + ω + 1)` lifted over any
commutative ring `R`: `(x₀ + x₁ ω)(y₀ + y₁ ω) = (x₀ y₀ + x₁ y₁) + (x₀ y₁ + x₁ y₀ + x₁ y₁) ω`
in characteristic `2`. -/
def f4MulBilin (R : Type*) [CommRing R] (x y : Fin 2 → R) : Fin 2 → R :=
  ![x 0 * y 0 + x 1 * y 1, x 0 * y 1 + x 1 * y 0 + x 1 * y 1]

/-- Predicate asserting that a `2 × 2 × 2` bilinear map `B` over `R` has bilinear rank `≤ r`. -/
def HasBilinearRankLE (R : Type*) [CommRing R] (r : ℕ)
    (B : (Fin 2 → R) → (Fin 2 → R) → (Fin 2 → R)) : Prop :=
  ∃ (u v w : Fin r → Fin 2 → R),
    ∀ (x y : Fin 2 → R) (k : Fin 2),
      B x y k =
        ∑ t : Fin r, (u t 0 * x 0 + u t 1 * x 1) * (v t 0 * y 0 + v t 1 * y 1) * w t k

private theorem zmod2_linform_exists_nonzero_zero (a b : ZMod 2) :
    ∃ x : Fin 2 → ZMod 2,
      (x = ![1, 0] ∨ x = ![0, 1] ∨ x = ![1, 1]) ∧ a * x 0 + b * x 1 = 0 := by
  fin_cases a <;> fin_cases b
  · exact ⟨![1, 0], Or.inl rfl, by decide⟩
  · exact ⟨![1, 0], Or.inl rfl, by decide⟩
  · exact ⟨![0, 1], Or.inr (Or.inl rfl), by decide⟩
  · exact ⟨![1, 1], Or.inr (Or.inr rfl), by decide⟩

private theorem f4MulBilin_zmod2_nonzero_of_nonzero {x y : Fin 2 → ZMod 2}
    (hx : x = ![1, 0] ∨ x = ![0, 1] ∨ x = ![1, 1])
    (hy : y = ![1, 0] ∨ y = ![0, 1] ∨ y = ![1, 1]) :
    f4MulBilin (ZMod 2) x y 0 ≠ 0 ∨ f4MulBilin (ZMod 2) x y 1 ≠ 0 := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide

/-- **Bilinear Rank of `𝔽_4` Multiplication Over `𝔽_2` Exceeds `2`
(`f4MulTensor_no_rank2_over_f2`):**
Over the ground field `ZMod 2`, `f4MulBilin (ZMod 2)` admits no rank-`2` bilinear decomposition. -/
theorem f4MulTensor_no_rank2_over_f2 :
    ¬ HasBilinearRankLE (ZMod 2) 2 (f4MulBilin (ZMod 2)) := by
  rintro ⟨u, v, w, hB⟩
  obtain ⟨x, hx_nz, hx0⟩ := zmod2_linform_exists_nonzero_zero (u 0 0) (u 0 1)
  obtain ⟨y, hy_nz, hy1⟩ := zmod2_linform_exists_nonzero_zero (v 1 0) (v 1 1)
  have hzero : ∀ k : Fin 2, f4MulBilin (ZMod 2) x y k = 0 := by
    intro k
    rw [hB x y k, Fin.sum_univ_two, hx0, hy1]
    ring
  rcases f4MulBilin_zmod2_nonzero_of_nonzero hx_nz hy_nz with h0 | h1
  · exact h0 (hzero 0)
  · exact h1 (hzero 1)

/-- **Exact Rank-`3` Karatsuba Decomposition Over `𝔽_2` (`f4MulTensor_rank3_over_f2`):**
Over `ZMod 2`, `f4MulBilin (ZMod 2)` has bilinear rank `≤ 3` (hence exact rank `3`). -/
theorem f4MulTensor_rank3_over_f2 :
    HasBilinearRankLE (ZMod 2) 3 (f4MulBilin (ZMod 2)) := by
  refine ⟨![![1, 0], ![0, 1], ![1, 1]],
    ![![1, 0], ![0, 1], ![1, 1]],
    ![![1, 1], ![1, 0], ![0, 1]], ?_⟩
  intro x y k
  have h2z : ∀ z : ZMod 2, z + z = 0 := by
    intro z; fin_cases z <;> decide
  fin_cases k
  · simp [f4MulBilin, Fin.sum_univ_three]
  · simp [f4MulBilin, Fin.sum_univ_three]
    calc
      x 0 * y 1 + x 1 * y 0 + x 1 * y 1
        = (x 0 * y 0 + x 0 * y 0) + x 0 * y 1 + x 1 * y 0 + x 1 * y 1 := by
            rw [h2z (x 0 * y 0), zero_add]
      _ = x 0 * y 0 + (x 0 + x 1) * (y 0 + y 1) := by ring

/-- Concrete 4-element quadratic extension field `F4 = 𝔽_2[ω] / (ω^2 + ω + 1)` represented on
`ZMod 2 × ZMod 2` as `re + im * ω`. -/
structure F4 where
  re : ZMod 2
  im : ZMod 2
deriving DecidableEq

@[ext] theorem F4.ext {a b : F4} (hre : a.re = b.re) (him : a.im = b.im) : a = b := by
  cases a; cases b; dsimp at hre him; subst hre; subst him; rfl

instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg F4 := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub F4 := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul F4 := ⟨fun a b => ⟨a.re * b.re + a.im * b.im, a.re * b.im + a.im * b.re + a.im * b.im⟩⟩

@[simp] private theorem f4_zero_re : (0 : F4).re = 0 := rfl
@[simp] private theorem f4_zero_im : (0 : F4).im = 0 := rfl
@[simp] private theorem f4_one_re : (1 : F4).re = 1 := rfl
@[simp] private theorem f4_one_im : (1 : F4).im = 0 := rfl
@[simp] private theorem f4_add_re (a b : F4) : (a + b).re = a.re + b.re := rfl
@[simp] private theorem f4_add_im (a b : F4) : (a + b).im = a.im + b.im := rfl
@[simp] private theorem f4_neg_re (a : F4) : (-a).re = -a.re := rfl
@[simp] private theorem f4_neg_im (a : F4) : (-a).im = -a.im := rfl
@[simp] private theorem f4_sub_re (a b : F4) : (a - b).re = a.re - b.re := rfl
@[simp] private theorem f4_sub_im (a b : F4) : (a - b).im = a.im - b.im := rfl
@[simp] private theorem f4_mul_re (a b : F4) : (a * b).re = a.re * b.re + a.im * b.im := rfl
@[simp] private theorem f4_mul_im (a b : F4) :
    (a * b).im = a.re * b.im + a.im * b.re + a.im * b.im := rfl

instance : CommRing F4 where
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  sub := (· - ·)
  mul := (· * ·)
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring

private theorem f4_isField : IsField F4 where
  exists_pair_ne := ⟨⟨0, 0⟩, ⟨1, 0⟩, by decide⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    rintro ⟨r, i⟩ hne
    refine ⟨⟨r + i, i⟩, ?_⟩
    fin_cases r <;> fin_cases i
    · exact False.elim (hne rfl)
    · ext <;> decide
    · ext <;> decide
    · ext <;> decide

/-- **Rank Collapse of `f4MulBilin` From `3` Down to `2` Over the Extension Field `F4`
(`f4MulTensor_rank2_over_f4`):**
Adjoining `ω = ⟨0, 1⟩` and `ω̄ = ⟨1, 1⟩` in `F4` diagonalizes `f4MulBilin F4` into `2` scalar
products `(x₀ + ω x₁)(y₀ + ω y₁)` and `(x₀ + ω̄ x₁)(y₀ + ω̄ y₁)`. -/
theorem f4MulTensor_rank2_over_f4 :
    HasBilinearRankLE F4 2 (f4MulBilin F4) := by
  let ω : F4 := ⟨0, 1⟩
  let ωb : F4 := ⟨1, 1⟩
  refine ⟨![![1, ω], ![1, ωb]], ![![1, ω], ![1, ωb]], ![![ωb, 1], ![ω, 1]], ?_⟩
  intro x y k
  have h2 : (2 : ZMod 2) = 0 := rfl
  have h3 : (3 : ZMod 2) = 1 := rfl
  have h4 : (4 : ZMod 2) = 0 := rfl
  have h5 : (5 : ZMod 2) = 1 := rfl
  have h6 : (6 : ZMod 2) = 0 := rfl
  have h7 : (7 : ZMod 2) = 1 := rfl
  have h8 : (8 : ZMod 2) = 0 := rfl
  have h10 : (10 : ZMod 2) = 0 := rfl
  have h11 : (11 : ZMod 2) = 1 := rfl
  have h13 : (13 : ZMod 2) = 1 := rfl
  have h21 : (21 : ZMod 2) = 1 := rfl
  fin_cases k <;> ext <;> simp [f4MulBilin, Fin.sum_univ_two, ω, ωb] <;> ring_nf <;>
    simp [h2, h3, h4, h5, h6, h7, h8, h10, h11, h13, h21]

/-- **Extension-Field Rank Upper Bounds Do Not Transfer to the Ground Field
(`extension_rank_bound_does_not_transfer_to_groundField`):**
`F4` is an explicit quadratic field extension of `ZMod 2` over which `f4MulBilin` satisfies
`rank_{F4} ≤ 2`, whereas over the ground field `ZMod 2` the exact same bilinear formula fails
`rank_{𝔽_2} ≤ 2` (`rank_{𝔽_2} = 3 > 2`). Since every ground-field decomposition lifts,
`rank_K(T) ≤ rank_F(T)` under any field extension `K ⊇ F`; thus an extension-field upper
bound `rank_K(T) ≤ 2q` cannot transfer down to `rank_F(T) ≤ 2q` (only lower bounds transfer
when the gate metric itself remains invariant under field extension). -/
theorem extension_rank_bound_does_not_transfer_to_groundField :
    IsField F4 ∧
    HasBilinearRankLE F4 2 (f4MulBilin F4) ∧
    ¬ HasBilinearRankLE (ZMod 2) 2 (f4MulBilin (ZMod 2)) :=
  ⟨f4_isField, f4MulTensor_rank2_over_f4, f4MulTensor_no_rank2_over_f2⟩

/-! ## Part 3: Unbounded Cost Gap Between Printed Nonscalar Complexity and `productQuotientCount` -/

/-- Straight-line arithmetic/division program step matching `DivisionModel` gate constructors. -/
inductive DivStep (F I : Type*) where
  | const (c : F)
  | input (v : I)
  | add (u v : ℕ)
  | sub (u v : ℕ)
  | mul (u v : ℕ)
  | quot (u v : ℕ)

/-- Syntactic constant-wire tag (`true` for `.const c` wires). -/
def isConstStep {F I : Type*} : DivStep F I → Bool
  | .const _ => true
  | _ => false

/-- Wire constant check at index `idx` of a straight-line program `P`. -/
def isConstWire {F I : Type*} (P : List (DivStep F I)) (idx : ℕ) : Bool :=
  match P[idx]? with
  | some s => isConstStep s
  | none => false

/-- Literal-constant nonscalar gate step counter: given a literal-constant wire test `isConst`
(instantiated by `isConstWire P`, testing whether an operand wire was introduced by a literal
`.const` instruction), counts `.mul u v` only when neither `u` nor `v` is a literal constant wire
and `.quot u v` only when the divisor `v` is not a literal constant wire. -/
def stepPrintedNonscalar {F I : Type*} (isConst : ℕ → Bool) : DivStep F I → ℕ
  | .mul u v => if !isConst u && !isConst v then 1 else 0
  | .quot _ v => if !isConst v then 1 else 0
  | _ => 0

def printedNonscalarCount {F I : Type*} (P : List (DivStep F I)) : ℕ :=
  (P.map (stepPrintedNonscalar (isConstWire P))).sum

/-- Formalized `DivisionModel.productQuotientCount` step cost: charges `+1` for every `.mul` and
every `.quot` step regardless of whether either operand is a field constant. -/
def stepLeanProdQuot {F I : Type*} : DivStep F I → ℕ
  | .mul _ _ => 1
  | .quot _ _ => 1
  | _ => 0

def leanProductQuotientCount {F I : Type*} (P : List (DivStep F I)) : ℕ :=
  (P.map stepLeanProdQuot).sum

/-- Tail of `m` repeated scalar multiplications multiplying wire `0` (`const c`) into the latest wire. -/
def repeatMulZero {F I : Type*} : ℕ → ℕ → List (DivStep F I)
  | 0, _ => []
  | k + 1, cur => .mul 0 cur :: repeatMulZero k (cur + 1)

/-- Straight-line program initializing wire `0 := const c`, wire `1 := input v`, and applying `m`
scalar multiplications by wire `0`. -/
def scalarMulChain {F I : Type*} (c : F) (v : I) (m : ℕ) : List (DivStep F I) :=
  .const c :: .input v :: repeatMulZero m 1

private theorem repeatMulZero_printed_zero {F I : Type*} (isConst : ℕ → Bool)
    (hc0 : isConst 0 = true) :
    ∀ (k cur : ℕ), ((repeatMulZero (F := F) (I := I) k cur).map (stepPrintedNonscalar isConst)).sum = 0
  | 0, _ => rfl
  | k + 1, cur => by
    simp [repeatMulZero, stepPrintedNonscalar, hc0, repeatMulZero_printed_zero isConst hc0 k (cur + 1)]

/-- **Zero Printed Nonscalar Cost of an `m`-Step Scalar-Multiplication Chain
(`scalarMulChain_printedNonscalarCost_zero`):**
Multiplying an input variable by a constant wire `m` times incurs `0` nonscalar gates under
printed Lemma 2.4's complexity definition. -/
theorem scalarMulChain_printedNonscalarCost_zero {F I : Type*} (c : F) (v : I) (m : ℕ) :
    printedNonscalarCount (scalarMulChain c v m) = 0 := by
  let P := scalarMulChain c v m
  have hc0 : isConstWire P 0 = true := rfl
  change ((P.map (stepPrintedNonscalar (isConstWire P))).sum) = 0
  have hcons : P = .const c :: .input v :: repeatMulZero m 1 := rfl
  conv_lhs => arg 1; arg 2; rw [hcons]
  simp only [List.map_cons, List.sum_cons, stepPrintedNonscalar, zero_add]
  exact repeatMulZero_printed_zero (isConstWire P) hc0 m 1

private theorem repeatMulZero_lean_count {F I : Type*} :
    ∀ (k cur : ℕ), ((repeatMulZero (F := F) (I := I) k cur).map stepLeanProdQuot).sum = k
  | 0, _ => rfl
  | k + 1, cur => by
    simp only [repeatMulZero, List.map_cons, List.sum_cons, stepLeanProdQuot,
      repeatMulZero_lean_count k (cur + 1)]
    omega

/-- **Linear `m` Cost of the Same Scalar-Multiplication Chain Under `productQuotientCount`
(`scalarMulChain_leanProductQuotientCount_eq`):**
The total `.mul`/`.quot` counter charges `m` gates on `scalarMulChain c v m`. -/
theorem scalarMulChain_leanProductQuotientCount_eq {F I : Type*} (c : F) (v : I) (m : ℕ) :
    leanProductQuotientCount (scalarMulChain c v m) = m := by
  unfold leanProductQuotientCount
  simp [scalarMulChain, stepLeanProdQuot, repeatMulZero_lean_count m 1]

/-- Polynomial semantics of `DivStep` over `MvPolynomial I F` (`[Field F]`):
evaluates `.const`, `.input`, `.add`, `.sub`, `.mul` in `MvPolynomial I F`, and evaluates
scalar division `.quot u v` by a literal constant wire `P[v]? = some (.const c)` as
`(env.getD u 0) * MvPolynomial.C (c⁻¹)` (returning `0` only for non-constant formal quotients
outside `MvPolynomial I F`). -/
noncomputable def evalDivStepPoly {F I : Type*} [Field F]
    (P : List (DivStep F I)) (env : List (MvPolynomial I F)) : DivStep F I → MvPolynomial I F
  | .const c => MvPolynomial.C c
  | .input v => MvPolynomial.X v
  | .add u v => env.getD u 0 + env.getD v 0
  | .sub u v => env.getD u 0 - env.getD v 0
  | .mul u v => env.getD u 0 * env.getD v 0
  | .quot u v =>
    Option.casesOn P[v]? 0 fun st =>
      DivStep.casesOn st (fun c => env.getD u 0 * MvPolynomial.C (c⁻¹))
        (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)

noncomputable def runDivStepsPoly {F I : Type*} [Field F]
    (P : List (DivStep F I)) (env : List (MvPolynomial I F)) :
    List (DivStep F I) → List (MvPolynomial I F)
  | [] => env
  | s :: ss => runDivStepsPoly P (env ++ [evalDivStepPoly P env s]) ss

noncomputable def evalDivProgPoly {F I : Type*} [Field F]
    (P : List (DivStep F I)) : MvPolynomial I F :=
  (runDivStepsPoly P [] P).getLastD 0

private theorem list_getLastD_concat {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b tl' => exact ih

private theorem list_getD_concat_lt {α : Type*} (l : List α) (x d : α) :
    ∀ {i : ℕ}, i < l.length → (l ++ [x]).getD i d = l.getD i d := by
  induction l with
  | nil =>
    intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  | cons a tl ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ j =>
      simp only [List.length_cons] at hi
      exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem list_getD_concat_length {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  induction l with
  | nil => rfl
  | cons _ tl ih => exact ih

private theorem runDivStepsPoly_repeatMulOne {F I : Type*} [Field F]
    (P : List (DivStep F I)) (v : I) :
    ∀ (k cur : ℕ) (env : List (MvPolynomial I F)),
      cur + 1 = env.length →
      env.getD 0 0 = 1 →
      env.getD cur 0 = MvPolynomial.X v →
      env.getLastD 0 = MvPolynomial.X v →
      (runDivStepsPoly P env (repeatMulZero (F := F) (I := I) k cur)).getLastD 0 =
        MvPolynomial.X v
  | 0, _, env, _, _, _, hlast => hlast
  | k + 1, cur, env, hlen, h0, hcur, _ => by
    dsimp [repeatMulZero, runDivStepsPoly, evalDivStepPoly]
    have hval : env.getD 0 0 * env.getD cur 0 = MvPolynomial.X v := by
      rw [h0, hcur, one_mul]
    rw [hval]
    let env' := env ++ [(MvPolynomial.X v : MvPolynomial I F)]
    apply runDivStepsPoly_repeatMulOne P v k (cur + 1) env'
    · simp [env', ← hlen]
    · have hpos : 0 < env.length := by omega
      rw [list_getD_concat_lt env _ 0 hpos]
      exact h0
    · have hcur_eq : cur + 1 = env.length := hlen
      rw [hcur_eq]
      exact list_getD_concat_length env _ 0
    · exact list_getLastD_concat env _ 0

/-- Single-step well-formedness for a division-free straight-line program at wire index `idx`:
forbids `.quot` and requires every binary gate `.add u w`, `.sub u w`, `.mul u w` to reference
strictly earlier wires `u < idx ∧ w < idx`. -/
def IsValidDivFreeStepAt {F I : Type*} (idx : ℕ) (s : DivStep F I) : Prop :=
  DivStep.casesOn s
    (fun _ => True)
    (fun _ => True)
    (fun u w => u < idx ∧ w < idx)
    (fun u w => u < idx ∧ w < idx)
    (fun u w => u < idx ∧ w < idx)
    (fun _ _ => False)

/-- Recursive wire-index validity across a division-free instruction suffix starting at `idx`. -/
def IsValidDivFreeSteps {F I : Type*} : ℕ → List (DivStep F I) → Prop
  | _, [] => True
  | idx, s :: rest => IsValidDivFreeStepAt idx s ∧ IsValidDivFreeSteps (idx + 1) rest

/-- Predicate certifying that `P` is a non-empty, division-free straight-line program in which
every operand wire strictly precedes its instruction (`u < idx ∧ w < idx`). -/
def IsValidDivFreeSLP {F I : Type*} (P : List (DivStep F I)) : Prop :=
  P ≠ [] ∧ IsValidDivFreeSteps 0 P

private theorem repeatMulZero_validDivFree {F I : Type*} :
    ∀ (k cur : ℕ), IsValidDivFreeSteps (cur + 1) (repeatMulZero (F := F) (I := I) k cur)
  | 0, _ => trivial
  | k + 1, cur =>
    ⟨⟨Nat.zero_lt_succ cur, Nat.lt_succ_self cur⟩, repeatMulZero_validDivFree k (cur + 1)⟩

private theorem scalarMulChain_isValidDivFreeSLP {F I : Type*} (c : F) (v : I) (m : ℕ) :
    IsValidDivFreeSLP (scalarMulChain c v m) :=
  ⟨List.cons_ne_nil _ _, trivial, trivial, repeatMulZero_validDivFree m 1⟩

/-- **Unbounded Gap Between Literal-Constant Nonscalar Gate Count and `productQuotientCount`
on Well-Formed Division-Free Straight-Line Programs
(`unbounded_gap_printedNonscalar_vs_leanProductQuotientCount`):**
For every `m : ℕ`, the explicit division-free straight-line program `scalarMulChain (1 : F) v m`
is well-formed (`IsValidDivFreeSLP`, every operand wire strictly preceding its instruction and
zero divisions), evaluates to `X_v`, and incurs `0` gates under the literal-constant wire counter
`printedNonscalarCount` (matching printed Lemma 2.4's nonconstant-operand rule on this witness,
since wire `0` is the constant `1` and every multiplied wire evaluates to `X_v`) while incurring
`leanProductQuotientCount = m`. -/
theorem unbounded_gap_printedNonscalar_vs_leanProductQuotientCount
    {F I : Type*} [Field F] (v : I) (m : ℕ) :
    IsValidDivFreeSLP (scalarMulChain (1 : F) v m) ∧
    evalDivProgPoly (scalarMulChain (1 : F) v m) = MvPolynomial.X v ∧
    printedNonscalarCount (scalarMulChain (1 : F) v m) = 0 ∧
    leanProductQuotientCount (scalarMulChain (1 : F) v m) = m ∧
    ∃ P : List (DivStep F I),
      IsValidDivFreeSLP P ∧
      evalDivProgPoly P = MvPolynomial.X v ∧
      printedNonscalarCount P = 0 ∧
      leanProductQuotientCount P = m := by
  let P := scalarMulChain (1 : F) v m
  have hval : evalDivProgPoly P = MvPolynomial.X v := by
    change (runDivStepsPoly P [] (.const (1 : F) :: .input v :: repeatMulZero m 1)).getLastD 0 =
      MvPolynomial.X v
    dsimp [runDivStepsPoly, evalDivStepPoly]
    simpa only [map_one] using
      runDivStepsPoly_repeatMulOne P v m 1 [1, MvPolynomial.X v] rfl rfl rfl rfl
  have hvalid : IsValidDivFreeSLP P := scalarMulChain_isValidDivFreeSLP (1 : F) v m
  have hp0 : printedNonscalarCount P = 0 := scalarMulChain_printedNonscalarCost_zero (1 : F) v m
  have hpm : leanProductQuotientCount P = m := scalarMulChain_leanProductQuotientCount_eq (1 : F) v m
  exact ⟨hvalid, hval, hp0, hpm, ⟨P, hvalid, hval, hp0, hpm⟩⟩

/-! ## Part 4: Ground-Field Finite-Field Zariski Collapse & Pointwise-vs.-Formal Separation -/

/-- Ground-field Zariski closure of a subset `S ⊆ (I → F)` cut out by polynomials in
`MvPolynomial I F`. -/
def zariskiClosureOver (F I : Type*) [CommSemiring F] (S : Set (I → F)) : Set (I → F) :=
  {x | ∀ p : MvPolynomial I F, (∀ y ∈ S, MvPolynomial.eval y p = 0) → MvPolynomial.eval x p = 0}

private noncomputable def pointIndicatorPoly {F I : Type*} [Field F] [Fintype F] [Fintype I]
    (x : I → F) : MvPolynomial I F :=
  ∏ i : I, (1 - (MvPolynomial.X i - MvPolynomial.C (x i)) ^ (Fintype.card F - 1))

private theorem eval_pointIndicatorPoly_self {F I : Type*} [Field F] [Fintype F] [Fintype I]
    (x : I → F) :
    MvPolynomial.eval x (pointIndicatorPoly x) = 1 := by
  have hgt : 1 < Fintype.card F := Fintype.one_lt_card
  have hne : Fintype.card F - 1 ≠ 0 := by omega
  unfold pointIndicatorPoly
  rw [map_prod]
  apply Finset.prod_eq_one
  intro i _
  simp [sub_self, zero_pow hne]

private theorem eval_pointIndicatorPoly_of_ne {F I : Type*} [Field F] [Fintype F] [Fintype I]
    (x y : I → F) (hyx : y ≠ x) :
    MvPolynomial.eval y (pointIndicatorPoly x) = 0 := by
  have hex : ∃ i : I, y i ≠ x i := by
    by_contra! hall
    exact hyx (funext hall)
  obtain ⟨i, hyi⟩ := hex
  unfold pointIndicatorPoly
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [map_sub, map_one, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [FiniteField.pow_card_sub_one_eq_one (y i - x i) (sub_ne_zero.mpr hyi), sub_self]

/-- **Every Subset of `F^I` Over a Finite Field Is Zariski-Closed Over `F`
(`finiteField_every_subset_zariskiClosed_over_groundField`):**
Over every finite field `F` and finite coordinate index `I`, the ground-field Zariski topology on
`I → F` is discrete (`zariskiClosureOver F I S = S` for every subset `S`). -/
theorem finiteField_every_subset_zariskiClosed_over_groundField
    (F I : Type*) [Field F] [Fintype F] [Fintype I] (S : Set (I → F)) :
    zariskiClosureOver F I S = S := by
  ext x
  constructor
  · intro hx
    by_contra hxS
    have hvanish : ∀ y ∈ S, MvPolynomial.eval y (pointIndicatorPoly x) = 0 := by
      intro y hyS
      exact eval_pointIndicatorPoly_of_ne x y (fun heq => hxS (heq ▸ hyS))
    have hx0 : MvPolynomial.eval x (pointIndicatorPoly x) = 0 :=
      hx (pointIndicatorPoly x) hvanish
    rw [eval_pointIndicatorPoly_self x] at hx0
    exact one_ne_zero hx0
  · intro hxS p hp
    exact hp x hxS

/-- Ground-field geometric border-rank predicate `T ∈ cl_F({S ∈ F^I | RankAtMost S})` testing
Zariski-closure degeneration restricted to ground-field points `F^I` rather than `F̄^I`. -/
def GroundFieldBorderRankAtMost {F I : Type*} [CommSemiring F]
    (RankAtMost : (I → F) → Prop) (T : I → F) : Prop :=
  T ∈ zariskiClosureOver F I {S | RankAtMost S}

/-- **Collapse of Literal Ground-Field Geometric Border Rank Over Every Finite Field
(`finiteField_groundField_borderRank_collapses_to_rank`):**
Over every finite field `F` and finite tensor index set `I`, taking the Zariski closure in `F^I`
collapses geometric border rank identically to exact rank (`GroundFieldBorderRankAtMost` ↔
`RankAtMost`), explaining why formal border rank requires algebraic-closure or `F[ε]` Laurent
degeneration rather than ground-field closure in `F^I`. -/
theorem finiteField_groundField_borderRank_collapses_to_rank
    {F I : Type*} [Field F] [Fintype F] [Fintype I]
    (RankAtMost : (I → F) → Prop) (T : I → F) :
    GroundFieldBorderRankAtMost RankAtMost T ↔ RankAtMost T := by
  unfold GroundFieldBorderRankAtMost
  rw [finiteField_every_subset_zariskiClosed_over_groundField F I {S | RankAtMost S}]
  rfl

/-- Formal polynomial correctness (`P_{i, j} = ∑_k X_{A, i, k} X_{B, k, j}` in `MvPolynomial`). -/
def FormalCorrectMatrixPoly {F : Type*} [CommSemiring F] (s : ℕ)
    (P : Fin s → Fin s → MvPolynomial (MatrixPairVar s) F) : Prop :=
  ∀ i j : Fin s, P i j = matMulEntryPoly s i j

/-- Pointwise matrix-product correctness on every ground-field assignment `a : MatrixPairVar s → F`. -/
def PointwiseCorrectMatrixPoly {F : Type*} [CommSemiring F] (s : ℕ)
    (P : Fin s → Fin s → MvPolynomial (MatrixPairVar s) F) : Prop :=
  ∀ (a : MatrixPairVar s → F) (i j : Fin s),
    MvPolynomial.eval a (P i j) = ∑ k : Fin s, a (Sum.inl (i, k)) * a (Sum.inr (k, j))

/-- **Pointwise Ground-Field Matrix Multiplication Does Not Imply `FormalCorrectMatrixPoly`
Over Finite Fields (`pointwise_matrixMul_without_formalCorrect_over_finiteField`):**
Over every finite field `F` and matrix order `s > 0`, there exist polynomial families `P` that
compute `(A B)_{i, j}` identically at every pair of ground-field matrices `(A, B) ∈ (F^(s × s))^2`
while violating `FormalCorrectMatrixPoly s P`. -/
theorem pointwise_matrixMul_without_formalCorrect_over_finiteField
    (F : Type*) [Field F] [Fintype F] {s : ℕ} (hs : 0 < s) :
    ∃ P : Fin s → Fin s → MvPolynomial (MatrixPairVar s) F,
      PointwiseCorrectMatrixPoly s P ∧ ¬ FormalCorrectMatrixPoly s P := by
  let i₀ : Fin s := ⟨0, hs⟩
  let v₀ : MatrixPairVar s := Sum.inl (i₀, i₀)
  let Z : MvPolynomial (MatrixPairVar s) F :=
    (MvPolynomial.X v₀) ^ Fintype.card F - MvPolynomial.X v₀
  refine ⟨fun i j => matMulEntryPoly s i j + if i = i₀ ∧ j = i₀ then Z else 0, ?_, ?_⟩
  · intro a i j
    dsimp only
    by_cases hij : i = i₀ ∧ j = i₀
    · rw [if_pos hij, map_add, finiteField_pow_card_sub_self_eval_zero v₀ a, add_zero]
      simp [matMulEntryPoly, map_sum, map_mul]
    · rw [if_neg hij, add_zero]
      simp [matMulEntryPoly, map_sum, map_mul]
  · classical
    intro hformal
    have h00 := hformal i₀ i₀
    simp only [and_self, ↓reduceIte] at h00
    have hZ0 : Z = 0 := by linear_combination h00
    exact finiteField_pow_card_sub_self_ne_zero v₀ hZ0

/-! ## Part 5: Exact Rank `2` Over `F4` (`¬ rank ≤ 1`) & Scalar-Division Cost Inflation -/

/-- **Bilinear Rank of `f4MulBilin` Over `F4` Exceeds `1` (`f4MulTensor_no_rank1_over_f4`):**
Combined with `f4MulTensor_rank2_over_f4`, this certifies that `f4MulBilin F4` has **exact**
bilinear rank `2` over `F4` (while having exact bilinear rank `3` over `ZMod 2`). -/
theorem f4MulTensor_no_rank1_over_f4 :
    ¬ HasBilinearRankLE F4 1 (f4MulBilin F4) := by
  rintro ⟨u, v, w, hB⟩
  have hid_right : ∀ x : Fin 2 → F4,
      f4MulBilin F4 x ![1, 0] 0 = x 0 ∧ f4MulBilin F4 x ![1, 0] 1 = x 1 := by
    intro x
    simp [f4MulBilin]
  by_cases hu0 : u 0 0 = 0 ∧ u 0 1 = 0
  · have hx0 := (hid_right ![1, 0]).1
    have hrank1 := hB ![1, 0] ![1, 0] 0
    rw [Fin.sum_univ_one, hu0.1, hu0.2] at hrank1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_mul, add_zero] at hx0 hrank1
    rw [hx0] at hrank1
    exact (by decide : (1 : F4) ≠ 0) hrank1
  · let x : Fin 2 → F4 := ![-u 0 1, u 0 0]
    have hker : u 0 0 * x 0 + u 0 1 * x 1 = 0 := by
      simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hz0 : x 0 = 0 := by
      have h1 := (hid_right x).1
      have h2 := hB x ![1, 0] 0
      rw [Fin.sum_univ_one, hker, zero_mul, zero_mul, h1] at h2
      exact h2
    have hz1 : x 1 = 0 := by
      have h1 := (hid_right x).2
      have h2 := hB x ![1, 0] 1
      rw [Fin.sum_univ_one, hker, zero_mul, zero_mul, h1] at h2
      exact h2
    simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_eq_zero] at hz0 hz1
    exact hu0 ⟨hz1, hz0⟩

/-- Tail of `m` repeated divisions by wire `0` (`const c`). -/
def repeatQuotZero {F I : Type*} : ℕ → ℕ → List (DivStep F I)
  | 0, _ => []
  | k + 1, cur => .quot cur 0 :: repeatQuotZero k (cur + 1)

/-- Straight-line program initializing wire `0 := const c`, wire `1 := input v`, and applying `m`
divisions by the constant divisor wire `0`. -/
def scalarDivChain {F I : Type*} (c : F) (v : I) (m : ℕ) : List (DivStep F I) :=
  .const c :: .input v :: repeatQuotZero m 1

private theorem repeatQuotZero_printed_zero {F I : Type*} (isConst : ℕ → Bool)
    (hc0 : isConst 0 = true) :
    ∀ (k cur : ℕ),
      ((repeatQuotZero (F := F) (I := I) k cur).map (stepPrintedNonscalar isConst)).sum = 0
  | 0, _ => rfl
  | k + 1, cur => by
    simp [repeatQuotZero, stepPrintedNonscalar, hc0,
      repeatQuotZero_printed_zero isConst hc0 k (cur + 1)]

private theorem repeatQuotZero_lean_count {F I : Type*} :
    ∀ (k cur : ℕ), ((repeatQuotZero (F := F) (I := I) k cur).map stepLeanProdQuot).sum = k
  | 0, _ => rfl
  | k + 1, cur => by
    simp only [repeatQuotZero, List.map_cons, List.sum_cons, stepLeanProdQuot,
      repeatQuotZero_lean_count k (cur + 1)]
    omega

private theorem runDivStepsPoly_repeatQuotOne {F I : Type*} [Field F]
    (P : List (DivStep F I)) (hP0 : P[0]? = some (.const (1 : F))) (v : I) :
    ∀ (k cur : ℕ) (env : List (MvPolynomial I F)),
      cur + 1 = env.length →
      env.getD cur 0 = MvPolynomial.X v →
      env.getLastD 0 = MvPolynomial.X v →
      (runDivStepsPoly P env (repeatQuotZero (F := F) (I := I) k cur)).getLastD 0 =
        MvPolynomial.X v
  | 0, _, env, _, _, hlast => hlast
  | k + 1, cur, env, hlen, hcur, _ => by
    dsimp [repeatQuotZero, runDivStepsPoly, evalDivStepPoly]
    rw [hP0]
    dsimp only
    have hval : env.getD cur 0 * MvPolynomial.C ((1 : F)⁻¹) = MvPolynomial.X v := by
      rw [hcur, inv_one, map_one, mul_one]
    rw [hval]
    let env' := env ++ [(MvPolynomial.X v : MvPolynomial I F)]
    apply runDivStepsPoly_repeatQuotOne P hP0 v k (cur + 1) env'
    · simp [env', ← hlen]
    · rw [hlen]
      exact list_getD_concat_length env _ 0
    · exact list_getLastD_concat env _ 0

/-- **Unbounded Scalar-Division Cost Gap Between Printed Nonscalar Complexity and
`productQuotientCount`
(`unbounded_gap_scalarDiv_printedNonscalar_vs_leanProductQuotientCount`):**
Dividing an input variable `m` times by the constant divisor wire `1 : F` computes the exact
polynomial `X_v` while incurring `0` nonscalar gates under printed Lemma 2.4's divisor-nonconstant
rule (`printedNonscalarCount = 0`) and charging `m` gates under `leanProductQuotientCount`. -/
theorem unbounded_gap_scalarDiv_printedNonscalar_vs_leanProductQuotientCount
    {F I : Type*} [Field F] (v : I) (m : ℕ) :
    evalDivProgPoly (scalarDivChain (1 : F) v m) = MvPolynomial.X v ∧
    printedNonscalarCount (scalarDivChain (1 : F) v m) = 0 ∧
    leanProductQuotientCount (scalarDivChain (1 : F) v m) = m := by
  refine ⟨?_, ?_, ?_⟩
  · let P := scalarDivChain (1 : F) v m
    have hP0 : P[0]? = some (.const (1 : F)) := rfl
    change (runDivStepsPoly P [] (.const (1 : F) :: .input v :: repeatQuotZero m 1)).getLastD 0 =
      MvPolynomial.X v
    dsimp [runDivStepsPoly, evalDivStepPoly]
    simpa only [map_one] using
      runDivStepsPoly_repeatQuotOne P hP0 v m 1 [1, MvPolynomial.X v] rfl rfl rfl
  · let P := scalarDivChain (1 : F) v m
    have hc0 : isConstWire P 0 = true := rfl
    change ((P.map (stepPrintedNonscalar (isConstWire P))).sum) = 0
    have hcons : P = .const (1 : F) :: .input v :: repeatQuotZero m 1 := rfl
    conv_lhs => arg 1; arg 2; rw [hcons]
    simp only [List.map_cons, List.sum_cons, stepPrintedNonscalar, zero_add]
    exact repeatQuotZero_printed_zero (isConstWire P) hc0 m 1
  · unfold leanProductQuotientCount
    simp [scalarDivChain, stepLeanProdQuot, repeatQuotZero_lean_count m 1]

end PaperProofs.OpenAIRefutation

end
