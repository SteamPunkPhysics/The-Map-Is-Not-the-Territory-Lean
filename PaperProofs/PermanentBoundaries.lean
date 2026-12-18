module

/-
Formal verification of permanent hardness boundaries, infinite Cartesian-grid formal polynomial
forcing, characteristic-5 translation-orbit Frobenius collapse vs. fixed diagonal-mask permanent
extraction and Laurent border equivalence, and flat-branch cycle-difference, two-arbitrary-hub
joint Walsh contraction, and sharpened two-hub log-size lower bounds (`PermanentBoundaries`).

Third-party Apache-2.0 attributions:
  1. `permanent_fromBlocks_zero21` adapts Mathlib4's `Matrix.det_fromBlocks_zero₂₁`
     (Copyright (c) 2018 Kenny Lau; authors Kenny Lau, Chris Hughes, Anne Baanen; Apache-2.0),
     removing determinant permutation signs for the permanent.
  2. `CircuitComputes` adapts the gate-list predicate from `Statement.lean` in
     `anthropics/formal-math` commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`
     (Copyright (c) 2026 Anthropic, PBC; Apache-2.0), adjusted for local namespace and universes.
-/
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Logic.Equiv.Set
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Tactic

@[expose] public section

namespace PaperProofs.PermanentBoundaries

open scoped BigOperators Polynomial

/-! ## Part 1: Infinite Cartesian-Grid Formal Polynomial Forcing -/

section CartesianGridForcing

/-- Any multivariate polynomial over `Fin 0` equals its constant evaluation at `Fin.elim0`. -/
private theorem mvPoly_fin0_eq_C_eval {R : Type*} [CommSemiring R]
    (F : MvPolynomial (Fin 0) R) :
    F = MvPolynomial.C (MvPolynomial.eval Fin.elim0 F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => rw [map_add, map_add, ← ihp, ← ihq]
  | mul_X _ i => exact Fin.elim0 i

/-- **Combinatorial Nullstellensatz on Infinite Cartesian Grids
(`mvPoly_eq_zero_of_eval_zero_on_infinite_grid`):**
Over any integral domain `R` (`[CommRing R] [IsDomain R]`), if `S : Fin m → Set R` has infinite
components `(S i).Infinite` for every `i : Fin m`, and `F : MvPolynomial (Fin m) R` vanishes at
every point of the Cartesian product `∏ i, S i`, then `F = 0` formally. -/
theorem mvPoly_eq_zero_of_eval_zero_on_infinite_grid {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (S : Fin m → Set R) (hS : ∀ i : Fin m, (S i).Infinite)
    (F : MvPolynomial (Fin m) R)
    (hzero : ∀ x : Fin m → R, (∀ i : Fin m, x i ∈ S i) → MvPolynomial.eval x F = 0) :
    F = 0 := by
  classical
  induction m with
  | zero =>
    rw [mvPoly_fin0_eq_C_eval F, hzero Fin.elim0 (fun i => Fin.elim0 i), map_zero]
  | succ m ih =>
    let p : Polynomial (MvPolynomial (Fin m) R) := MvPolynomial.finSuccEquiv R m F
    have hp0 : p = 0 := by
      apply Polynomial.ext
      intro d
      simp only [Polynomial.coeff_zero]
      apply ih (fun i : Fin m => S i.succ) (fun i => hS i.succ) (p.coeff d)
      intro x_rest hx_rest
      let q : Polynomial R := p.map (MvPolynomial.eval x_rest)
      have hqd : q.coeff d = MvPolynomial.eval x_rest (p.coeff d) := by
        simp [q, Polynomial.coeff_map]
      rw [← hqd]
      have hq0 : q = 0 := by
        by_contra hq_ne
        have hsub : S 0 ⊆ (q.roots.toFinset : Set R) := by
          intro y hy
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne,
            Polynomial.IsRoot.def]
          have hall : ∀ j : Fin (m + 1), (Fin.cons y x_rest : Fin (m + 1) → R) j ∈ S j := by
            intro j
            refine Fin.cases ?_ ?_ j
            · simpa using hy
            · intro i
              simpa using hx_rest i
          have hev := hzero (Fin.cons y x_rest : Fin (m + 1) → R) hall
          rw [MvPolynomial.eval_eq_eval_mv_eval' x_rest y F] at hev
          simpa [p, q] using hev
        exact hS 0 ((q.roots.toFinset).finite_toSet.subset hsub)
      simp [hq0]
    apply (MvPolynomial.finSuccEquiv R m).injective
    simpa [p] using hp0

/-- **Infinite Cartesian-Grid Multivariate Polynomial Identity
(`mvPoly_eq_of_infinite_cartesian_grid`):**
Over any integral domain `R`, two formal polynomials `P, Q : MvPolynomial (Fin m) R` agreeing on
an infinite Cartesian grid `∏ i, S i` are identical (`P = Q`). -/
theorem mvPoly_eq_of_infinite_cartesian_grid {R : Type*} [CommRing R] [IsDomain R]
    {m : ℕ} (S : Fin m → Set R) (hS : ∀ i : Fin m, (S i).Infinite)
    (P Q : MvPolynomial (Fin m) R)
    (heq : ∀ x : Fin m → R, (∀ i : Fin m, x i ∈ S i) →
      MvPolynomial.eval x P = MvPolynomial.eval x Q) :
    P = Q := by
  have h0 : P - Q = 0 := by
    apply mvPoly_eq_zero_of_eval_zero_on_infinite_grid S hS (P - Q)
    intro x hx
    rw [map_sub, heq x hx, sub_self]
  exact sub_eq_zero.mp h0

/-- **Finite-Branch Selector Forcing on Infinite Cartesian Grids
(`finite_branch_cartesian_grid_forces_poly`):**
Over any integral domain `R`, if `S : Fin m → Set R` has infinite components `(S i).Infinite` and
a finite family of `B` polynomials `P : Fin B → MvPolynomial (Fin m) R` pointwise covers `Q` across
the Cartesian grid `∏ i, S i`, then at least one branch `b : Fin B` satisfies `P b = Q` as a formal
multivariate polynomial. -/
theorem finite_branch_cartesian_grid_forces_poly {R : Type*} [CommRing R] [IsDomain R]
    {m B : ℕ} (S : Fin m → Set R) (hS : ∀ i : Fin m, (S i).Infinite)
    (P : Fin B → MvPolynomial (Fin m) R) (Q : MvPolynomial (Fin m) R)
    (hcover : ∀ x : Fin m → R, (∀ i : Fin m, x i ∈ S i) →
      ∃ b : Fin B, MvPolynomial.eval x (P b) = MvPolynomial.eval x Q) :
    ∃ b : Fin B, P b = Q := by
  let F : MvPolynomial (Fin m) R := ∏ b : Fin B, (P b - Q)
  have hF0 : F = 0 := by
    apply mvPoly_eq_zero_of_eval_zero_on_infinite_grid S hS F
    intro x hx
    obtain ⟨b, hb⟩ := hcover x hx
    dsimp [F]
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    rw [map_sub, hb, sub_self]
  dsimp [F] at hF0
  obtain ⟨b, _, hb0⟩ := Finset.prod_eq_zero_iff.mp hF0
  exact ⟨b, sub_eq_zero.mp hb0⟩

/-- Generic `n × n` indeterminate matrix over `MvPolynomial (Fin (n * n)) R` indexed via
`finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)`. -/
noncomputable def indetMatrix (n : ℕ) (R : Type*) [CommSemiring R] :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) R) :=
  Matrix.of fun i j => MvPolynomial.X (finProdFinEquiv (i, j))

/-- Evaluating the formal permanent of `indetMatrix n R` at `x : Fin (n * n) → R` produces the
matrix permanent `(Matrix.of fun i j => x (finProdFinEquiv (i, j))).permanent`. -/
theorem eval_permanent_indetMatrix {R : Type*} [CommSemiring R] (n : ℕ)
    (x : Fin (n * n) → R) :
    MvPolynomial.eval x (indetMatrix n R).permanent =
      (Matrix.of fun i j : Fin n => x (finProdFinEquiv (i, j))).permanent := by
  unfold Matrix.permanent indetMatrix
  simp [map_sum, map_prod]

/-- **Infinite Cartesian-Grid Formal Permanent Forcing
(`finite_branch_cartesian_grid_forces_permanent`):**
Over any integral domain `R` (for example `ℤ` or `ℚ` on a product of `n^2` disjoint infinite prime
sets), any finite family of `B` polynomial circuits `P : Fin B → MvPolynomial (Fin (n * n)) R`
evaluating to the `n × n` permanent at every point of `∏ k, S k` contains a branch `b : Fin B`
formally identical to `(indetMatrix n R).permanent`. -/
theorem finite_branch_cartesian_grid_forces_permanent {R : Type*} [CommRing R] [IsDomain R]
    {n B : ℕ} (S : Fin (n * n) → Set R) (hS : ∀ k : Fin (n * n), (S k).Infinite)
    (P : Fin B → MvPolynomial (Fin (n * n)) R)
    (hcover : ∀ x : Fin (n * n) → R, (∀ k : Fin (n * n), x k ∈ S k) →
      ∃ b : Fin B,
        MvPolynomial.eval x (P b) =
          (Matrix.of fun i j : Fin n => x (finProdFinEquiv (i, j))).permanent) :
    ∃ b : Fin B, P b = (indetMatrix n R).permanent := by
  apply finite_branch_cartesian_grid_forces_poly S hS P (indetMatrix n R).permanent
  intro x hx
  obtain ⟨b, hb⟩ := hcover x hx
  refine ⟨b, ?_⟩
  rw [eval_permanent_indetMatrix, hb]

/-- **Rational-Branch Infinite Cartesian-Grid Forcing (`finite_branch_rational_cartesian_grid_forces_poly`):**
Over any integral domain `R`, if `S : Fin m → Set R` has infinite components `(S i).Infinite` and
finitely many rational branches `(p_b, q_b)` (`b : Fin B`) cover `Q` across `∏ i, S i` with
nonvanishing denominator (`eval x (q b) ≠ 0` and `eval x (p b) = eval x (q b) * eval x Q`),
then there exists a branch `b : Fin B` with `q b ≠ 0` and `p b = q b * Q` formally in
`MvPolynomial (Fin m) R`. -/
theorem finite_branch_rational_cartesian_grid_forces_poly {R : Type*} [CommRing R] [IsDomain R]
    {m B : ℕ} (S : Fin m → Set R) (hS : ∀ i : Fin m, (S i).Infinite)
    (p q : Fin B → MvPolynomial (Fin m) R) (Q : MvPolynomial (Fin m) R)
    (hcover : ∀ x : Fin m → R, (∀ i : Fin m, x i ∈ S i) →
      ∃ b : Fin B,
        MvPolynomial.eval x (q b) ≠ 0 ∧
        MvPolynomial.eval x (p b) = MvPolynomial.eval x (q b) * MvPolynomial.eval x Q) :
    ∃ b : Fin B, q b ≠ 0 ∧ p b = q b * Q := by
  classical
  let active : Finset (Fin B) := (Finset.univ : Finset (Fin B)).filter (fun b => q b ≠ 0)
  let F : MvPolynomial (Fin m) R := ∏ b ∈ active, (p b - q b * Q)
  have hF0 : F = 0 := by
    apply mvPoly_eq_zero_of_eval_zero_on_infinite_grid S hS F
    intro x hx
    obtain ⟨b, hqb_ne, hpeq⟩ := hcover x hx
    have hb_act : b ∈ active := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ b, ?_⟩
      intro hq0
      rw [hq0, map_zero] at hqb_ne
      exact hqb_ne rfl
    dsimp [F]
    rw [map_prod]
    apply Finset.prod_eq_zero hb_act
    rw [map_sub, map_mul, hpeq, sub_self]
  dsimp [F] at hF0
  obtain ⟨b, hb_act, hb0⟩ := Finset.prod_eq_zero_iff.mp hF0
  exact ⟨b, (Finset.mem_filter.mp hb_act).2, sub_eq_zero.mp hb0⟩

/-- **Rational-Branch Infinite Cartesian-Grid Formal Permanent Forcing
(`finite_branch_rational_cartesian_grid_forces_permanent`):**
Over any integral domain `R`, if `S : Fin (n * n) → Set R` has infinite components `(S k).Infinite`
and finitely many rational polynomial pairs `(p_b, q_b)` (`b : Fin B`) cover the `n × n` permanent
at every matrix on `∏ k, S k` (`eval x (q b) ≠ 0` and `eval x (p b) = eval x (q b) * per(X)`),
then there exists `b : Fin B` such that `q b ≠ 0` and `p b = q b * (indetMatrix n R).permanent`
identically as formal `MvPolynomial`s. -/
theorem finite_branch_rational_cartesian_grid_forces_permanent {R : Type*} [CommRing R] [IsDomain R]
    {n B : ℕ} (S : Fin (n * n) → Set R) (hS : ∀ k : Fin (n * n), (S k).Infinite)
    (p q : Fin B → MvPolynomial (Fin (n * n)) R)
    (hcover : ∀ x : Fin (n * n) → R, (∀ k : Fin (n * n), x k ∈ S k) →
      ∃ b : Fin B,
        MvPolynomial.eval x (q b) ≠ 0 ∧
        MvPolynomial.eval x (p b) =
          MvPolynomial.eval x (q b) *
            (Matrix.of fun i j : Fin n => x (finProdFinEquiv (i, j))).permanent) :
    ∃ b : Fin B, q b ≠ 0 ∧ p b = q b * (indetMatrix n R).permanent := by
  apply finite_branch_rational_cartesian_grid_forces_poly S hS p q (indetMatrix n R).permanent
  intro x hx
  obtain ⟨b, hqb, hpb⟩ := hcover x hx
  refine ⟨b, hqb, ?_⟩
  rw [eval_permanent_indetMatrix, hpb]

end CartesianGridForcing

/-! ## Part 2: Characteristic-`p` and Characteristic-`5` Translation-Orbit Frobenius Collapse -/

section TranslationFrobenius

open MulAction Finset Fintype

/-- Weighted fixed-point congruence for finite `p`-group actions in characteristic `p`:
orbits of non-fixed points have cardinality `p^k` (`k ≥ 1`) and vanish modulo `p`. -/
theorem invariant_sum_pgroup {p : ℕ} [Fact p.Prime] {G A R : Type*} [Group G] [Fintype A]
    [MulAction G A] [CommRing R] [CharP R p] (pgroup : IsPGroup p G) (w : A → R)
    (inv : ∀ (g : G) a, w (g • a) = w a) [Fintype (fixedPoints G A)] :
    ∑ a, w a = ∑ a : fixedPoints G A, w a.1 := by
  classical
  let Q := Quotient (orbitRel G A)
  let π : A → Q := Quotient.mk''
  letI : Fintype Q := Fintype.ofFinite _
  let mass (q : Q) := ∑ y : { y : A // π y = q }, w y.1
  have collapse (x : A) : mass (π x) = (Fintype.card (orbit G x) : R) * w x := by
    have same (y : {y : A // π y = π x}) : w y.1 = w x := by
      obtain ⟨g, hg⟩ := mem_orbit_iff.mp (Quotient.exact' y.2)
      rw [← hg, inv]
    have count : Fintype.card {y : A // π y = π x} = Fintype.card (orbit G x) :=
      Fintype.card_congr
        { toFun := fun y => ⟨y.1, Quotient.exact' y.2⟩
          invFun := fun y => ⟨y.1, Quotient.sound' y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    simp only [mass, same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, count]
  calc
    ∑ a, w a = ∑ q : Q, mass q := (Fintype.sum_fiberwise π w).symm
    _ = ∑ a : fixedPoints G A, w a.1 := by
      apply Eq.symm
      apply Fintype.sum_of_injective (fun a : fixedPoints G A => π a.1)
      · intro a b hab
        exact Subtype.ext (mem_fixedPoints'.mp b.2 a.1 (Quotient.exact' hab))
      · intro q
        refine Quotient.inductionOn' q (fun x hoff => ?_)
        obtain ⟨k, hk⟩ := pgroup.card_orbit x
        rw [Nat.card_eq_fintype_card] at hk
        have hn : k ≠ 0 := by
          intro h0
          exact hoff ⟨⟨x, mem_fixedPoints_iff_card_orbit_eq_one.mpr (by simpa [h0] using hk)⟩, rfl⟩
        rw [collapse, hk, Nat.cast_pow, CharP.cast_eq_zero R p, zero_pow hn, zero_mul]
      · intro a
        rw [collapse, mem_fixedPoints_iff_card_orbit_eq_one.mp a.2]
        simp

private def leftConjShift {G : Type*} [Group G] (g : G) (σ : Equiv.Perm G) : Equiv.Perm G :=
  ((Equiv.mulLeft g⁻¹).trans σ).trans (Equiv.mulLeft g)

private def leftConjAction (G : Type*) [Group G] : MulAction G (Equiv.Perm G) where
  smul := leftConjShift
  one_smul σ := Equiv.ext fun x => by
    change 1 * σ ((1 : G)⁻¹ * x) = σ x
    simp
  mul_smul g h σ := Equiv.ext fun x => by
    change (g * h) * σ ((g * h)⁻¹ * x) = g * (h * σ (h⁻¹ * (g⁻¹ * x)))
    simp [mul_assoc]

/-- Regular group-convolution matrix `K_{y, x} = h(x⁻¹ * y)`. -/
def regularKernel {G R : Type*} [Group G] (h : G → R) : Matrix G G R :=
  fun y x => h (x⁻¹ * y)

/-- For every finite `p`-group `G` and every commutative ring `R` of characteristic `p`,
`(regularKernel h).permanent = (∑ x, h x)^|G|`. -/
theorem permanent_regular_pgroup {G R : Type*} [Group G] [Fintype G] [DecidableEq G]
    [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] (pgroup : IsPGroup p G)
    (h : G → R) :
    (regularKernel h).permanent = (∑ x, h x) ^ Fintype.card G := by
  classical
  letI : MulAction G (Equiv.Perm G) := leftConjAction G
  letI : Fintype (fixedPoints G (Equiv.Perm G)) := Fintype.ofFinite _
  let permWeight (s : Equiv.Perm G) : R := ∏ x : G, h (x⁻¹ * s x)
  have hshift : ∀ (g : G) (s : Equiv.Perm G), permWeight (g • s) = permWeight s := by
    intro g s
    dsimp [permWeight]
    convert Equiv.prod_comp (Equiv.mulLeft g⁻¹) (fun x => h (x⁻¹ * s x)) using 1
    change ∏ x : G, h (x⁻¹ * (g * s (g⁻¹ * x))) = _
    simp [mul_assoc]
  let rightTrans : G ≃ fixedPoints G (Equiv.Perm G) :=
    { toFun := fun a => ⟨Equiv.mulRight a, mem_fixedPoints.mpr fun g => by
        ext x
        change g * ((g⁻¹ * x) * a) = x * a
        simp [mul_assoc]⟩
      invFun := fun s => s.1 1
      left_inv := fun a => by simp
      right_inv := fun s => by
        apply Subtype.ext
        ext x
        have eq := DFunLike.congr_fun (mem_fixedPoints.mp s.2 x) x
        change x * s.1 (x⁻¹ * x) = s.1 x at eq
        simpa using eq }
  calc
    (regularKernel h).permanent = ∑ σ : Equiv.Perm G, permWeight σ := rfl
    _ = ∑ σ : fixedPoints G (Equiv.Perm G), permWeight σ.1 :=
      invariant_sum_pgroup pgroup permWeight hshift
    _ = ∑ x : G, h x ^ Fintype.card G := by
      rw [← rightTrans.sum_comp (fun s => permWeight s.1)]
      apply Finset.sum_congr rfl
      intro a _
      simp [permWeight, rightTrans]
    _ = (∑ x, h x) ^ Fintype.card G := by
      obtain ⟨d, hd⟩ := pgroup.exists_card_eq
      rw [Nat.card_eq_fintype_card] at hd
      rw [hd, sum_pow_char_pow]

private theorem permanent_submatrix_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommSemiring R] (e : α ≃ β) (M : Matrix β β R) :
    (M.submatrix e e).permanent = M.permanent := by
  unfold Matrix.permanent
  rw [← (Equiv.permCongr e).sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← e.prod_comp]
  apply Finset.prod_congr rfl
  intro x _
  simp [Matrix.submatrix, Equiv.permCongr_apply]

/-- **Characteristic-5 Translation-Orbit Frobenius Permanent Identity
(`char5_translation_permanent_frobenius`):**
Over every commutative ring `R` of characteristic `5`, the permanent of the unmasked group
convolution `C(h)_{y, x} = h(y - x)` on `(ZMod 5)^d` collapses to `(∑ x, h x)^(5^d)`. -/
theorem char5_translation_permanent_frobenius {R : Type*} [CommRing R] [CharP R 5] (d : ℕ)
    (h : (Fin d → ZMod 5) → R) :
    (Matrix.of fun (y x : Fin d → ZMod 5) => h (y - x)).permanent =
      (∑ x, h x) ^ (5 ^ d) := by
  classical
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A := Fin d → ZMod 5
  have hG : IsPGroup 5 (Multiplicative A) := ZModModule.isPGroup_multiplicative 5 A
  have main := permanent_regular_pgroup hG (fun x : Multiplicative A => h x.toAdd)
  have card : Fintype.card (Multiplicative A) = 5 ^ d := by
    rw [Fintype.card_congr (Multiplicative.toAdd : Multiplicative A ≃ A)]
    simp [A]
  have hsum : (∑ x : Multiplicative A, h x.toAdd) = ∑ x : A, h x :=
    Equiv.sum_comp (Multiplicative.toAdd : Multiplicative A ≃ A) h
  have hsub :
      (Matrix.of fun (y x : Fin d → ZMod 5) => h (y - x)) =
        (regularKernel (fun x : Multiplicative A => h x.toAdd)).submatrix
          (Multiplicative.ofAdd : A ≃ Multiplicative A)
          (Multiplicative.ofAdd : A ≃ Multiplicative A) := by
    ext y x
    dsimp [Matrix.submatrix, regularKernel]
    change h (y - x) = h (-x + y)
    rw [sub_eq_add_neg, add_comm]
  rw [hsub, permanent_submatrix_equiv, main, card, hsum]

end TranslationFrobenius

/-! ## Part 3: Bipartite Marked Block, Fixed Diagonal-Mask Extraction & Laurent Border Circuits -/

section MaskedPermanentAndBorder

open Equiv Equiv.Perm Finset Fintype Polynomial

/-- Upper block-triangular permanent factorization over every `CommSemiring R`. -/
theorem permanent_fromBlocks_zero21 {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (A : Matrix m m R) (B : Matrix m n R) (D : Matrix n n R) :
    (Matrix.fromBlocks A B 0 D).permanent = A.permanent * D.permanent := by
  classical
  simp_rw [Matrix.permanent]
  convert Eq.symm <|
    sum_subset (M := R) (subset_univ ((sumCongrHom m n).range : Set (Perm (m ⊕ n))).toFinset) ?_
  · simp_rw [Finset.sum_mul_sum, ← sum_product', univ_product_univ]
    refine sum_nbij (fun σ ↦ σ.fst.sumCongr σ.snd) ?_ ?_ ?_ ?_
    · intro σ _; rw [Set.mem_toFinset]; exact ⟨σ, rfl⟩
    · intro σ₁ _ σ₂ _ h
      have h2 : ∀ x, Perm.sumCongr σ₁.fst σ₁.snd x = Perm.sumCongr σ₂.fst σ₂.snd x :=
        DFunLike.congr_fun h
      simp only [Sum.map_inr, Sum.map_inl, Perm.sumCongr_apply, Sum.forall, Sum.inl.injEq,
        Sum.inr.injEq] at h2
      ext x
      · exact h2.left x
      · exact h2.right x
    · intro σ hσ
      rw [mem_coe, Set.mem_toFinset] at hσ
      obtain ⟨σ₁₂, hσ₁₂⟩ := hσ
      exact ⟨σ₁₂, by simp, hσ₁₂⟩
    · simp only [forall_prop_of_true, Prod.forall, mem_univ]
      intro σ₁ σ₂
      rw [Fintype.prod_sum_type]
      simp
  · rintro σ - hσn
    have h1 : ¬∀ x, ∃ y, Sum.inl y = σ (Sum.inl x) := by
      rw [Set.mem_toFinset] at hσn
      simpa only [Set.MapsTo, Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff] using
        mt mem_sumCongrHom_range_of_perm_mapsTo_inl hσn
    obtain ⟨a, ha⟩ := not_forall.mp h1
    rcases hx : σ (Sum.inl a) with a2 | b
    · exact absurd hx.symm ((not_exists.mp ha) a2)
    · apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl a))
      rw [hx, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- Lower block-triangular permanent factorization over every `CommSemiring R`. -/
theorem permanent_fromBlocks_zero12 {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (A : Matrix m m R) (B : Matrix n m R) (D : Matrix n n R) :
    (Matrix.fromBlocks A 0 B D).permanent = A.permanent * D.permanent := by
  rw [← Matrix.permanent_transpose, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    permanent_fromBlocks_zero21, Matrix.permanent_transpose, Matrix.permanent_transpose]

/-- **Bipartite Marked-Block Permanent Identity (`permanent_bipartite_marked`):**
`per [[0, A], [I, 0]] = per A` over every `CommSemiring R`. -/
theorem permanent_bipartite_marked {m R : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]
    (A : Matrix m m R) :
    (Matrix.fromBlocks 0 A (1 : Matrix m m R) 0).permanent = A.permanent := by
  let P : Matrix (m ⊕ m) (m ⊕ m) R := Matrix.fromBlocks 0 A 1 0
  have h : P.submatrix id (Equiv.sumComm m m) = Matrix.fromBlocks A 0 0 (1 : Matrix m m R) := by
    ext (i | i) (j | j) <;> rfl
  change P.permanent = A.permanent
  rw [← Matrix.permanent_permute_rows (Equiv.sumComm m m) P, h, permanent_fromBlocks_zero21,
    Matrix.permanent_one, mul_one]

/-- Diagonal-mask polynomial matrix `A + X * D_right`, adding `X` exclusively to the right-block
diagonal `Sum.inr b`. -/
noncomputable def guardedMatrix {m n R : Type*} [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (A : Matrix (m ⊕ n) (m ⊕ n) R) : Matrix (m ⊕ n) (m ⊕ n) R[X] :=
  fun i j ↦ match j with
    | .inl a => C (A i (.inl a))
    | .inr b => C (A i (.inr b)) + if i = .inr b then X else 0

/-- **Fixed Diagonal-Mask Coefficient Extraction (`coeff_permanent_guarded`):**
Extracting `[X^|n|] per(guardedMatrix A)` isolates `(A.submatrix Sum.inl Sum.inl).permanent`. -/
theorem coeff_permanent_guarded {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (A : Matrix (m ⊕ n) (m ⊕ n) R) :
    (guardedMatrix A).permanent.coeff (Fintype.card n) =
      (A.submatrix Sum.inl Sum.inl).permanent := by
  classical
  let Q := Matrix.fromBlocks (A.submatrix Sum.inl Sum.inl) (0 : Matrix m n R)
    (A.submatrix Sum.inr Sum.inl) (1 : Matrix n n R)
  have hleft (i : m ⊕ n) (a : m) : Q i (.inl a) = A i (.inl a) := by
    cases i <;> rfl
  have hright (i : m ⊕ n) (b : n) :
      Q i (.inr b) = if i = .inr b then 1 else 0 := by
    cases i <;> simp [Q, Matrix.one_apply]
  calc
    (guardedMatrix A).permanent.coeff (Fintype.card n) = Q.permanent := by
      rw [Matrix.permanent, Polynomial.finsetSum_coeff, Matrix.permanent]
      apply Finset.sum_congr rfl
      intro σ _
      rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
      simp only [hleft, hright]
      let p : n → R[X] := fun b ↦ guardedMatrix A (σ (.inr b)) (.inr b)
      change ((∏ a, C (A (σ (.inl a)) (.inl a))) * ∏ b, p b).coeff _ = _
      rw [← map_prod, Polynomial.coeff_C_mul]
      have hbound (b : n) : (p b).natDegree ≤ 1 := by
        by_cases h : σ (.inr b) = .inr b
        · simpa [p, guardedMatrix, h] using (Polynomial.natDegree_X_le (R := R))
        · simp [p, guardedMatrix, h]
      have htop := Polynomial.coeff_prod_of_natDegree_le (s := (Finset.univ : Finset n))
        p 1 (fun b _ ↦ hbound b)
      simp only [Finset.card_univ, mul_one] at htop
      rw [htop]
      congr 1
      apply Finset.prod_congr rfl
      intro b _
      by_cases h : σ (.inr b) = .inr b <;> simp [p, guardedMatrix, h]
    _ = (A.submatrix Sum.inl Sum.inl).permanent := by
      simp [Q, permanent_fromBlocks_zero12]

theorem coeff_guarded_marked {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (A : Matrix ((m ⊕ m) ⊕ n) ((m ⊕ m) ⊕ n) R) (U : Matrix m m R)
    (h : A.submatrix Sum.inl Sum.inl = Matrix.fromBlocks 0 U (1 : Matrix m m R) 0) :
    (guardedMatrix A).permanent.coeff (Fintype.card n) = U.permanent := by
  rw [coeff_permanent_guarded, h, permanent_bipartite_marked]

/-- Ambient group sites `H × H × ZMod 5` separating forward and reverse differences by `ZMod 5` tags. -/
abbrev RouteSites (H : Type*) := H × H × ZMod 5

def markedSite {m H : Type*} [AddCommGroup H] (e : m ↪ H) : m ⊕ m → RouteSites H
  | .inl a => (e a, 0, 1)
  | .inr b => (0, e b, 0)

theorem markedSite_injective {m H : Type*} [AddCommGroup H] (e : m ↪ H) :
    Function.Injective (markedSite e) := by
  intro a b h
  cases a with
  | inl a =>
    cases b with
    | inl b => exact congrArg Sum.inl (e.injective (congrArg Prod.fst h))
    | inr b => exact False.elim ((by decide : (1 : ZMod 5) ≠ 0) (congrArg (fun u ↦ u.2.2) h))
  | inr a =>
    cases b with
    | inl b => exact False.elim ((by decide : (0 : ZMod 5) ≠ 1) (congrArg (fun u ↦ u.2.2) h))
    | inr b => exact congrArg Sum.inr (e.injective (congrArg (fun u ↦ u.2.1) h))

noncomputable def extendMatrixEntries {m H R : Type*} [CommSemiring R]
    (e : m ↪ H) (A : Matrix m m R) (z : H × H) : R :=
  Function.extend (fun ij : m × m ↦ (e ij.1, e ij.2)) (fun ij ↦ A ij.1 ij.2) (fun _ ↦ 0) z

theorem extendMatrixEntries_apply {m H R : Type*} [CommSemiring R]
    (e : m ↪ H) (A : Matrix m m R) (a b : m) :
    extendMatrixEntries e A (e a, e b) = A a b := by
  have hi : Function.Injective (fun ij : m × m ↦ (e ij.1, e ij.2)) := fun _ _ h =>
    Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))
  exact hi.extend_apply (fun ij ↦ A ij.1 ij.2) (fun _ ↦ 0) (a, b)

noncomputable def routeKernel {m H R : Type*} [AddCommGroup H] [CommSemiring R]
    (e : m ↪ H) (A : Matrix m m R) (z : RouteSites H) : R := by
  classical
  exact if z.2.2 = 1 then extendMatrixEntries e A (z.1, -z.2.1)
    else if z.2.2 = -1 ∧ -z.1 = z.2.1 ∧ z.2.1 ∈ Set.range e then 1 else 0

noncomputable def routedConvolution {m H R : Type*} [AddCommGroup H] [CommSemiring R]
    (e : m ↪ H) (A : Matrix m m R) : Matrix (RouteSites H) (RouteSites H) R :=
  fun u v ↦ routeKernel e A (u - v)

theorem routedConvolution_marked {m H R : Type*} [AddCommGroup H] [CommSemiring R] [DecidableEq m]
    (e : m ↪ H) (A : Matrix m m R) :
    (routedConvolution e A).submatrix (markedSite e) (markedSite e) =
      Matrix.fromBlocks 0 A (1 : Matrix m m R) 0 := by
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have h04 : (0 : ZMod 5) ≠ -1 := by decide
  have h14 : (1 : ZMod 5) ≠ -1 := by decide
  ext (i | i) (j | j) <;>
    simp [Matrix.submatrix, routedConvolution, routeKernel, markedSite, Matrix.one_apply,
      h01, h04, h14, e.injective.eq_iff, extendMatrixEntries_apply, eq_comm]

noncomputable def routeSiteOrder {m H : Type*} [AddCommGroup H] (e : m ↪ H) :
    (m ⊕ m) ⊕ ((Set.range (markedSite e))ᶜ : Set (RouteSites H)) ≃ RouteSites H := by
  classical
  exact ((Equiv.ofInjective _ (markedSite_injective e)).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range (markedSite e)))

open Classical in
/-- **Routed Group-Convolution Masked Permanent Extraction (`routed_permanent_exact`):**
Over every `CommSemiring R` (including characteristic `5`), adding one fixed diagonal guard outside
the `2|m|` marked sites of `routedConvolution e A` extracts `A.permanent` as `[X^(|Sites| - 2|m|)]`. -/
theorem routed_permanent_exact {m H R : Type*} [AddCommGroup H] [Fintype m] [Fintype H]
    [DecidableEq m] [CommSemiring R] (e : m ↪ H) (A : Matrix m m R) :
    (guardedMatrix ((routedConvolution e A).submatrix (routeSiteOrder e) (routeSiteOrder e))).permanent.coeff
      (Fintype.card (RouteSites H) - 2 * Fintype.card m) = A.permanent := by
  classical
  have hcard := Fintype.card_congr (routeSiteOrder e)
  rw [Fintype.card_sum, Fintype.card_sum] at hcard
  have hexponent : Fintype.card (RouteSites H) - 2 * Fintype.card m =
      Fintype.card ((Set.range (markedSite e))ᶜ : Set (RouteSites H)) := by omega
  rw [hexponent]
  apply coeff_guarded_marked _ A
  change (routedConvolution e A).submatrix (markedSite e) (markedSite e) = _
  exact routedConvolution_marked e A

/-- Base-5 digit coordinate space of order `≤ 5 k` sufficient to embed `Fin k`. -/
abbrev Base5Digits (k : ℕ) := Fin (Nat.log 5 k + 1) → ZMod 5

open Classical in
/-- Fixed-route masked permanent recovery predicate over any `CommSemiring S` and finite group `H`. -/
def RecoversMaskedPermanent {m H : Type*} [AddCommGroup H] [Fintype m] [Fintype H]
    [DecidableEq m] (S : Type*) [CommSemiring S] (e : m ↪ H) : Prop :=
  ∀ A : Matrix m m S,
    (guardedMatrix ((routedConvolution e A).submatrix (routeSiteOrder e) (routeSiteOrder e))).permanent.coeff
      (Fintype.card (RouteSites H) - 2 * Fintype.card m) = A.permanent

/-- **Universal `125 k^2` Five-Valued Group Masked-Permanent Reduction
(`five_group_masked_permanent_reduction`):**
For every `k ≠ 0` and every `CommSemiring S`, there exists a fixed embedding `e : Fin k ↪ Base5Digits k`
into an abelian `5`-group of site count `|RouteSites (Base5Digits k)| ≤ 125 * k^2` that extracts
`A.permanent` for every `k × k` matrix `A : Matrix (Fin k) (Fin k) S`. -/
theorem five_group_masked_permanent_reduction (S : Type*) [CommSemiring S] (k : ℕ) (hk : k ≠ 0) :
    ∃ e : Fin k ↪ Base5Digits k,
      Fintype.card (RouteSites (Base5Digits k)) ≤ 125 * k ^ 2 ∧
      RecoversMaskedPermanent S e := by
  have hemb : Nonempty (Fin k ↪ Base5Digits k) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Base5Digits] using (Nat.lt_pow_succ_log_self (b := 5) (by decide) k).le
  obtain ⟨e⟩ := hemb
  have hbound : 5 ^ (Nat.log 5 k + 1) ≤ k * 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 5 hk)
  have hsites : Fintype.card (RouteSites (Base5Digits k)) ≤ 125 * k ^ 2 := by
    calc
      Fintype.card (RouteSites (Base5Digits k)) = 5 * (5 ^ (Nat.log 5 k + 1)) ^ 2 := by
        simp [RouteSites, Base5Digits]
        ring
      _ ≤ 5 * (k * 5) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound 2)
      _ = 125 * k ^ 2 := by ring
  exact ⟨e, hsites, fun A => routed_permanent_exact e A⟩

/-- Degree bound `natDegree (per (guardedMatrix A)) ≤ |n|`. -/
theorem guardedMatrix_degree_le {m n R : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (A : Matrix (m ⊕ n) (m ⊕ n) R) :
    (guardedMatrix A).permanent.natDegree ≤ Fintype.card n := by
  classical
  unfold Matrix.permanent
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_prod_le _ _).trans
  rw [Fintype.sum_sum_type]
  have left : (∑ a : m, ((guardedMatrix A) (σ (.inl a)) (.inl a)).natDegree) = 0 := by
    simp [guardedMatrix]
  rw [left, zero_add]
  calc
    _ ≤ ∑ _ : n, 1 := by
      apply Finset.sum_le_sum
      intro b _
      by_cases h : σ (Sum.inr b) = Sum.inr b
      · simpa [guardedMatrix, h] using (Polynomial.natDegree_X_le (R := R))
      · simp [guardedMatrix, h]
    _ = Fintype.card n := by simp

/-- Normalized inverse evaluation identity `(p.reflect d).eval₂ ι ε = p.eval₂ ι (⅟ε) * ε^d`. -/
theorem reflect_scaled_eval {R K : Type*} [CommSemiring R] [CommSemiring K]
    {p : R[X]} {d : ℕ} (hd : p.natDegree ≤ d) (ι : R →+* K) (ε : K) [Invertible ε] :
    (p.reflect d).eval₂ ι ε = p.eval₂ ι (⅟ε) * ε ^ d := by
  have hr : (p.reflect d).natDegree ≤ d :=
    Polynomial.natDegree_reflect_le.trans (max_le le_rfl hd)
  simpa using (Polynomial.eval₂_reflect_mul_pow ι ε d (p.reflect d) hr).symm

/-- **Laurent Border Degeneration of Guarded Permanent (`guarded_border_degeneration`):**
Substituting `X = ε⁻¹` and scaling by `ε^|n|` recovers `(A.submatrix Sum.inl Sum.inl).permanent + ε * e(ε)`
with regular polynomial remainder `e : R[X]`. -/
theorem guarded_border_degeneration {m n R K : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommSemiring R] [CommSemiring K]
    (A : Matrix (m ⊕ n) (m ⊕ n) R) :
    ∃ e : R[X], ∀ (ι : R →+* K) (ε : K) [Invertible ε],
      (guardedMatrix A).permanent.eval₂ ι (⅟ε) * ε ^ Fintype.card n =
        ι (A.submatrix Sum.inl Sum.inl).permanent + ε * e.eval₂ ι ε := by
  let p := (guardedMatrix A).permanent
  let b := p.reflect (Fintype.card n)
  have hc : b.coeff 0 = (A.submatrix Sum.inl Sum.inl).permanent := by
    simpa [b, p, Polynomial.revAt_zero] using coeff_permanent_guarded A
  refine ⟨b.divX, fun ι ε _ => ?_⟩
  rw [← reflect_scaled_eval (guardedMatrix_degree_le A) ι ε]
  change b.eval₂ ι ε = _
  have decomposition : b = C ((A.submatrix Sum.inl Sum.inl).permanent) + X * b.divX := by
    rw [← hc, add_comm, Polynomial.X_mul_divX_add]
  conv_lhs => rw [decomposition]
  simp

/-- Formal Laurent parameter `ε = t^1` in `LaurentSeries F`. -/
noncomputable def laurentParam (F : Type*) [Field F] : LaurentSeries F :=
  HahnSeries.single (1 : ℤ) (1 : F)

open Classical in
/-- **Exact Laurent-Series Border Extraction (`routed_laurent_border`):**
Over any field `F`, evaluating the guarded routed convolution permanent at `(laurentParam F)⁻¹`
and multiplying by `(laurentParam F)^(|Sites| - 2|m|)` yields `A.permanent + ε * error(ε)` in
`LaurentSeries F`. -/
theorem routed_laurent_border {m H F : Type*} [AddCommGroup H] [Fintype m] [Fintype H]
    [DecidableEq m] [Field F] (e : m ↪ H) (A : Matrix m m F) :
    ∃ error : F[X],
      (guardedMatrix ((routedConvolution e A).submatrix (routeSiteOrder e) (routeSiteOrder e))).permanent.eval₂
          (algebraMap F (LaurentSeries F)) (laurentParam F)⁻¹
          * (laurentParam F) ^ (Fintype.card (RouteSites H) - 2 * Fintype.card m) =
        algebraMap F (LaurentSeries F) A.permanent
          + laurentParam F * error.eval₂ (algebraMap F (LaurentSeries F)) (laurentParam F) := by
  classical
  have nonzero : laurentParam F ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  letI := invertibleOfNonzero nonzero
  have hcard := Fintype.card_congr (routeSiteOrder e)
  rw [Fintype.card_sum, Fintype.card_sum] at hcard
  have hexponent : Fintype.card (RouteSites H) - 2 * Fintype.card m =
      Fintype.card ((Set.range (markedSite e))ᶜ : Set (RouteSites H)) := by omega
  let B := (routedConvolution e A).submatrix (routeSiteOrder e) (routeSiteOrder e)
  have block : (B.submatrix Sum.inl Sum.inl).permanent = A.permanent := by
    change ((routedConvolution e A).submatrix (markedSite e) (markedSite e)).permanent = A.permanent
    rw [routedConvolution_marked, permanent_bipartite_marked]
  obtain ⟨err, law⟩ := guarded_border_degeneration (K := LaurentSeries F) B
  refine ⟨err, ?_⟩
  rw [hexponent, ← block]
  simpa only [invOf_eq_inv] using (law (algebraMap F (LaurentSeries F)) (laurentParam F))

/-- Straight-line arithmetic circuit gate-count predicate (`s` total input/constant/add/mul gates),
adapted from `Statement.lean` (`anthropics/formal-math` `11b6c7e`, Apache-2.0). -/
def CircuitComputes {R ι : Type*} [CommSemiring R] (p : MvPolynomial ι R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial ι R,
    (∀ k < s, (∃ v : ι, l k = MvPolynomial.X v) ∨ (∃ a : R, l k = MvPolynomial.C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨
      (∃ i < k, ∃ j < k, l k = l i * l j)) ∧ ∃ k < s, l k = p

/-- Variable/constant specialization preserves circuit size `s`. -/
theorem circuit_specialize {R S ι κ : Type*} [CommSemiring R] [CommSemiring S]
    (ψ : MvPolynomial ι R →+* MvPolynomial κ S)
    (variableGates : ∀ i, (∃ j, ψ (MvPolynomial.X i) = MvPolynomial.X j) ∨
      ∃ a, ψ (MvPolynomial.X i) = MvPolynomial.C a)
    (constantGates : ∀ a, ∃ b, ψ (MvPolynomial.C a) = MvPolynomial.C b)
    {p : MvPolynomial ι R} {s : ℕ} (h : CircuitComputes p s) :
    CircuitComputes (ψ p) s := by
  obtain ⟨l, gates, k, hk, out⟩ := h
  refine ⟨fun i => ψ (l i), ?_, k, hk, congrArg ψ out⟩
  intro i hi
  dsimp only
  rcases gates i hi with ⟨v, hv⟩ | ⟨a, ha⟩ | ⟨u, hu, v, hv, eq⟩ | ⟨u, hu, v, hv, eq⟩
  · rw [hv]
    rcases variableGates v with hvar | hconst
    · exact Or.inl hvar
    · exact Or.inr (Or.inl hconst)
  · obtain ⟨b, hb⟩ := constantGates a
    exact Or.inr (Or.inl ⟨b, (congrArg ψ ha).trans hb⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv, by rw [eq, map_add]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨u, hu, v, hv, by rw [eq, map_mul]⟩))

/-- **Size-`(s + 2)` Border Scaling Lemma (`circuit_specialize_and_scale`):**
Specializing a size-`s` circuit via `ψ` and multiplying by scalar `C a` (such as `ε^(M - 2n)` in
`LaurentSeries F`) produces a valid circuit of size `s + 2`. -/
theorem circuit_specialize_and_scale {R S ι κ : Type*} [CommSemiring R] [CommSemiring S]
    (ψ : MvPolynomial ι R →+* MvPolynomial κ S)
    (variableGates : ∀ i, (∃ j, ψ (MvPolynomial.X i) = MvPolynomial.X j) ∨
      ∃ a, ψ (MvPolynomial.X i) = MvPolynomial.C a)
    (constantGates : ∀ a, ∃ b, ψ (MvPolynomial.C a) = MvPolynomial.C b)
    {p : MvPolynomial ι R} {s : ℕ} (a : S) (h : CircuitComputes p s) :
    CircuitComputes (MvPolynomial.C a * ψ p) (s + 2) := by
  classical
  obtain ⟨l, gates, out, hout, eqout⟩ := circuit_specialize ψ variableGates constantGates h
  let l' : ℕ → MvPolynomial κ S := fun k =>
    if k < s then l k else if k = s then MvPolynomial.C a else MvPolynomial.C a * ψ p
  have old (k : ℕ) (hk : k < s) : l' k = l k := by simp [l', hk]
  have scalar : l' s = MvPolynomial.C a := by simp [l']
  have answer : l' (s + 1) = MvPolynomial.C a * ψ p := by simp [l']
  refine ⟨l', ?_, s + 1, by omega, answer⟩
  intro k hk
  by_cases before : k < s
  · rcases gates k before with ⟨v, hv⟩ | ⟨b, hb⟩ | ⟨i, hi, j, hj, eq⟩ | ⟨i, hi, j, hj, eq⟩
    · exact Or.inl ⟨v, (old k before).trans hv⟩
    · exact Or.inr (Or.inl ⟨b, (old k before).trans hb⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, hi, j, hj, by
        rw [old k before, old i (hi.trans before), old j (hj.trans before), eq]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, by
        rw [old k before, old i (hi.trans before), old j (hj.trans before), eq]⟩))
  · rcases (show k = s ∨ k = s + 1 by omega) with rfl | rfl
    · exact Or.inr (Or.inl ⟨a, scalar⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨s, by omega, out, by omega, by
        rw [answer, scalar, old out hout, eqout]⟩))

end MaskedPermanentAndBorder

/-! ## Part 4: Flat-Branch Cycle-Difference Walsh Contraction, Two-Hub Joint Contraction & Sharpened Lower Bound -/

section FlatBranchAndHubWidth

/-- Binary `±1` character factor `(-1)^(a ∧ b)` in a field `K`. -/
def binarySign {K : Type*} [Field K] (a b : Bool) : K :=
  if a && b then -1 else 1

/-- Walsh character `χ_t(d) = ∏_{i ∈ D} (-1)^(t_i ∧ d_i)` on `(D → Bool)`. -/
def binaryCharacter {K D : Type*} [Field K] [Fintype D] (t d : D → Bool) : K :=
  ∏ i : D, binarySign (K := K) (t i) (d i)

/-- **Walsh Character Orthogonality (`binaryCharacter_orthogonality`):**
Summing `binaryCharacter t d` over all `t : D → Bool` isolates the zero syndrome `d = false` with
weight `2^|D|`. -/
theorem binaryCharacter_orthogonality {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (d : D → Bool) :
    ∑ t : D → Bool, binaryCharacter (K := K) t d =
      if d = (fun _ => false) then (2 : K) ^ Fintype.card D else 0 := by
  classical
  simp only [binaryCharacter, ← Fintype.prod_sum (fun i b => binarySign (K := K) b (d i))]
  split_ifs with h
  · subst d
    simp [binarySign, one_add_one_eq_two]
  · obtain ⟨i, hi⟩ : ∃ i, d i = true := by
      by_contra! hn
      exact h (funext fun i => by simpa using hn i)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi, binarySign]

/-- Bitwise XOR difference `a ⊕ b` on `(D → Bool)`. -/
def xorVec {D : Type*} (a b : D → Bool) : D → Bool :=
  fun i => xor (a i) (b i)

theorem binaryCharacter_xorVec {K D : Type*} [Field K] [Fintype D]
    (t a b : D → Bool) :
    binaryCharacter (K := K) t (xorVec a b) =
      binaryCharacter (K := K) t a * binaryCharacter (K := K) t b := by
  have hsign : ∀ u v w : Bool,
      binarySign (K := K) u (xor v w) = binarySign (K := K) u v * binarySign (K := K) u w := by
    intro u v w
    cases u <;> cases v <;> cases w <;> simp [binarySign]
  simp only [binaryCharacter, xorVec, hsign, Finset.prod_mul_distrib]

/-- **Full-Local-Rank Identity Cycle-Difference Table (`identity_diff_matrix_eq_one`):**
Constraining a vertex table to the zero-difference indicator `1[y ⊕ x = 0]` yields the exact
`2^|D| × 2^|D|` identity matrix (attaining full local rank `Q = 2^|D|`). -/
theorem identity_diff_matrix_eq_one {K D : Type*} [Field K] [Fintype D] [DecidableEq D] :
    Matrix.of (fun (x y : D → Bool) =>
      if xorVec y x = (fun _ => false) then (1 : K) else 0) =
    (1 : Matrix (D → Bool) (D → Bool) K) := by
  ext x y
  have hiff : (xorVec y x = fun _ => false) ↔ x = y := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      cases hx : x i <;> cases hy : y i <;> simp [xorVec, hx, hy] at hi <;> rfl
    · rintro rfl
      funext i
      simp [xorVec]
  simp [Matrix.of_apply, Matrix.one_apply, hiff]

/-- Walsh-Fourier transform `f̂(s) = ∑_b χ_s(b) f(b)` on `(D → Bool)`. -/
def walshTransform {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (f : (D → Bool) → K) (s : D → Bool) : K :=
  ∑ b : D → Bool, binaryCharacter (K := K) s b * f b

/-- XOR convolution `(f ⋆ g)(z) = ∑_x f(x) g(z ⊕ x)` along two adjacent cycle edges. -/
def xorConv {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (f g : (D → Bool) → K) (z : D → Bool) : K :=
  ∑ x : D → Bool, f x * g (xorVec z x)

/-- Iterated XOR convolution around a list of `k` cycle-difference vertex tables. -/
def xorConvList {K D : Type*} [Field K] [Fintype D] [DecidableEq D] :
    List ((D → Bool) → K) → ((D → Bool) → K)
  | [] => fun z => if z = (fun _ => false) then 1 else 0
  | f :: fs => xorConv f (xorConvList fs)

theorem walshTransform_xorConv {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (f g : (D → Bool) → K) (s : D → Bool) :
    walshTransform (xorConv f g) s = walshTransform f s * walshTransform g s := by
  unfold walshTransform xorConv
  have hlhs :
      (∑ b : D → Bool, binaryCharacter (K := K) s b * ∑ x : D → Bool, f x * g (xorVec b x)) =
      ∑ y : D → Bool, ∑ x : D → Bool, binaryCharacter (K := K) s x * (f y * g (xorVec x y)) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hlhs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  let shiftEquiv : (D → Bool) ≃ (D → Bool) :=
    { toFun := fun z => xorVec z y
      invFun := fun z => xorVec z y
      left_inv := fun z => by funext i; dsimp [xorVec]; cases z i <;> cases y i <;> rfl
      right_inv := fun z => by funext i; dsimp [xorVec]; cases z i <;> cases y i <;> rfl }
  rw [← Equiv.sum_comp shiftEquiv
    (fun x => binaryCharacter (K := K) s x * (f y * g (xorVec x y)))]
  apply Finset.sum_congr rfl
  intro z _
  dsimp [shiftEquiv]
  have hinv : xorVec (xorVec z y) y = z := by
    funext i; dsimp [xorVec]; cases z i <;> cases y i <;> rfl
  rw [hinv, binaryCharacter_xorVec]
  ring

/-- **Flat-Branch Cycle-Difference Walsh Contraction (`cycle_diff_walsh_contraction`):**
For any list `hs` of cycle-difference vertex tables on `(D → Bool)`, summing the pointwise
product of their Walsh transforms `∏_{h ∈ hs} ĥ(s)` equals `2^|D|` times the closed-cycle
contraction `(xorConvList hs)(0)`. -/
theorem cycle_diff_walsh_contraction {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (hs : List ((D → Bool) → K)) :
    (∑ s : D → Bool, (hs.map (fun h => walshTransform h s)).prod) =
      (2 : K) ^ Fintype.card D * xorConvList hs (fun _ => false) := by
  have hprod : ∀ s : D → Bool,
      (hs.map (fun h => walshTransform h s)).prod = walshTransform (xorConvList hs) s := by
    intro s
    induction hs with
    | nil =>
      simp [xorConvList, walshTransform, binaryCharacter, binarySign]
    | cons h tl ih =>
      simp only [List.map_cons, List.prod_cons, ih, xorConvList, walshTransform_xorConv]
  simp_rw [hprod]
  unfold walshTransform
  rw [Finset.sum_comm]
  calc
    (∑ b : D → Bool, ∑ s : D → Bool, binaryCharacter (K := K) s b * xorConvList hs b) =
        ∑ b : D → Bool, (∑ s : D → Bool, binaryCharacter (K := K) s b) * xorConvList hs b := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
    _ = (2 : K) ^ Fintype.card D * xorConvList hs (fun _ => false) := by
      simp [binaryCharacter_orthogonality]

/-! ### Two-Arbitrary-Hub Joint Walsh Contraction (`two_hub_joint_walsh_contraction`) -/

private theorem xorVec_eq_false_iff {D : Type*} (a b : D → Bool) :
    (xorVec a b = fun _ => false) ↔ a = b := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    cases ha : a i <;> cases hb : b i <;> simp [xorVec, ha, hb] at hi <;> rfl
  · rintro rfl
    funext i
    simp [xorVec]

/-- Iterated bitwise XOR sum across `m` difference vectors `Fin m → (D → Bool)`. -/
def finXor {D : Type*} : {m : ℕ} → (Fin m → D → Bool) → (D → Bool)
  | 0, _ => fun _ => false
  | _ + 1, f => xorVec (f 0) (finXor (fun r => f r.succ))

theorem binaryCharacter_finXor {K D : Type*} [Field K] [Fintype D]
    {m : ℕ} (s : D → Bool) (f : Fin m → D → Bool) :
    binaryCharacter (K := K) s (finXor f) =
      ∏ v : Fin m, binaryCharacter (K := K) s (f v) := by
  induction m with
  | zero => simp [finXor, binaryCharacter, binarySign]
  | succ m ih =>
    rw [finXor, binaryCharacter_xorVec, ih, Fin.prod_univ_succ]

/-- Coordinate-wise path-side filter keeping coordinates `i : D` where `sel i = b`
(`true` = `+` path `u → w`, `false` = `-` path `w → u`). -/
def maskSide {D : Type*} (b : Bool) (sel δ : D → Bool) : D → Bool :=
  fun i => if sel i = b then δ i else false

/-- Per-vertex frequency selector routing coordinate `i : D` to `sPlus i` when the non-hub vertex
lies on the `+` path (`sel i = true`) and to `sMinus i` when it lies on the `-` path (`sel i = false`). -/
def selectSideFreq {D : Type*} (sel sPlus sMinus : D → Bool) : D → Bool :=
  fun i => if sel i then sPlus i else sMinus i

theorem binaryCharacter_maskSide_mul {K D : Type*} [Field K] [Fintype D]
    (sel sPlus sMinus δ : D → Bool) :
    binaryCharacter (K := K) sPlus (maskSide true sel δ) *
      binaryCharacter (K := K) sMinus (maskSide false sel δ) =
    binaryCharacter (K := K) (selectSideFreq sel sPlus sMinus) δ := by
  unfold binaryCharacter maskSide selectSideFreq
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  cases sel i <;> simp [binarySign]

/-- 2D Walsh-Fourier transform of an unrestricted `Q × Q` hub table
`F : (D → Bool) → (D → Bool) → K` (`Q = 2^|D|`). -/
def walshTransform2D {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (F : (D → Bool) → (D → Bool) → K) (sIn sOut : D → Bool) : K :=
  ∑ x : D → Bool, ∑ y : D → Bool,
    binaryCharacter (K := K) sIn x * binaryCharacter (K := K) sOut y * F x y

/-- Exact partition-function contraction `Z` of two completely unrestricted `Q × Q` hub tables
`Fu, Fw : (D → Bool) → (D → Bool) → K` coupled through `m` non-hub cycle-difference tables
`h v` (`v : Fin m`) with arbitrary cross-cycle `+`/`-` path incidence `side : Fin m → D → Bool`
(`xw = yu ⊕ Δ+` along `u → w` and `xu = yw ⊕ Δ-` along `w → u`). -/
def twoHubContraction {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    {m : ℕ} (Fu Fw : (D → Bool) → (D → Bool) → K)
    (side : Fin m → D → Bool) (h : Fin m → (D → Bool) → K) : K :=
  ∑ yu : D → Bool, ∑ yw : D → Bool, ∑ δ : Fin m → (D → Bool),
    let deltaPlus := finXor (fun v => maskSide true (side v) (δ v))
    let deltaMinus := finXor (fun v => maskSide false (side v) (δ v))
    Fu (xorVec yw deltaMinus) yu * Fw (xorVec yu deltaPlus) yw *
      ∏ v : Fin m, h v (δ v)

private theorem walshTransform2D_eq_sum_out {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (F : (D → Bool) → (D → Bool) → K) (sIn sOut : D → Bool) :
    walshTransform2D F sIn sOut =
      ∑ y : D → Bool,
        binaryCharacter (K := K) sOut y *
          (∑ x : D → Bool, binaryCharacter (K := K) sIn x * F x y) := by
  unfold walshTransform2D
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem walsh1D_shift_inversion {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    (g : (D → Bool) → K) (a b : D → Bool) :
    (∑ s : D → Bool,
      binaryCharacter (K := K) s a * binaryCharacter (K := K) s b *
        (∑ x : D → Bool, binaryCharacter (K := K) s x * g x)) =
    (2 : K) ^ Fintype.card D * g (xorVec a b) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    (∑ x : D → Bool, ∑ s : D → Bool,
        binaryCharacter (K := K) s a * binaryCharacter (K := K) s b *
          (binaryCharacter (K := K) s x * g x)) =
      ∑ x : D → Bool,
        (∑ s : D → Bool, binaryCharacter (K := K) s (xorVec x (xorVec a b))) * g x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [binaryCharacter_xorVec, binaryCharacter_xorVec]
      ring
    _ = (2 : K) ^ Fintype.card D * g (xorVec a b) := by
      simp [binaryCharacter_orthogonality, xorVec_eq_false_iff]

/-- **Scaled Two-Arbitrary-Hub Joint Walsh Contraction (`two_hub_joint_walsh_contraction_scaled`):**
Over every field `K`, summing the 2D Walsh transforms of two unrestricted `Q × Q` hub tables
`Fu, Fw` against the joint non-separable non-hub gain
`H(s+, s-) = ∏_v walshTransform (h v) (selectSideFreq (side v) s+ s-)` equals `Q^2 = (2^|D|)^2`
times `twoHubContraction Fu Fw side h`. -/
theorem two_hub_joint_walsh_contraction_scaled {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    {m : ℕ} (Fu Fw : (D → Bool) → (D → Bool) → K)
    (side : Fin m → D → Bool) (h : Fin m → (D → Bool) → K) :
    (∑ sPlus : D → Bool, ∑ sMinus : D → Bool,
      walshTransform2D Fu sMinus sPlus *
        walshTransform2D Fw sPlus sMinus *
        ∏ v : Fin m, walshTransform (h v) (selectSideFreq (side v) sPlus sMinus)) =
    ((2 : K) ^ Fintype.card D) ^ 2 * twoHubContraction Fu Fw side h := by
  have hnonhub : ∀ (sPlus sMinus : D → Bool),
      (∏ v : Fin m, walshTransform (h v) (selectSideFreq (side v) sPlus sMinus)) =
      ∑ δ : Fin m → (D → Bool),
        binaryCharacter (K := K) sPlus (finXor (fun v => maskSide true (side v) (δ v))) *
        binaryCharacter (K := K) sMinus (finXor (fun v => maskSide false (side v) (δ v))) *
        (∏ v : Fin m, h v (δ v)) := by
    intro sPlus sMinus
    unfold walshTransform
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro δ _
    rw [Finset.prod_mul_distrib, binaryCharacter_finXor, binaryCharacter_finXor]
    congr 1
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    exact (binaryCharacter_maskSide_mul (side v) sPlus sMinus (δ v)).symm
  simp_rw [hnonhub, Finset.mul_sum]
  have hcomm_δ :
      (∑ sPlus : D → Bool, ∑ sMinus : D → Bool, ∑ δ : Fin m → (D → Bool),
        walshTransform2D Fu sMinus sPlus * walshTransform2D Fw sPlus sMinus *
          (binaryCharacter sPlus (finXor fun v => maskSide true (side v) (δ v)) *
            binaryCharacter sMinus (finXor fun v => maskSide false (side v) (δ v)) *
            ∏ v : Fin m, h v (δ v))) =
      ∑ δ : Fin m → (D → Bool), ∑ sPlus : D → Bool, ∑ sMinus : D → Bool,
        walshTransform2D Fu sMinus sPlus * walshTransform2D Fw sPlus sMinus *
          (binaryCharacter sPlus (finXor fun v => maskSide true (side v) (δ v)) *
            binaryCharacter sMinus (finXor fun v => maskSide false (side v) (δ v)) *
            ∏ v : Fin m, h v (δ v)) := by
    conv_lhs =>
      arg 2; ext sPlus
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hcomm_δ]
  have hfixed_δ : ∀ δ : Fin m → (D → Bool),
      (∑ sPlus : D → Bool, ∑ sMinus : D → Bool,
        walshTransform2D Fu sMinus sPlus * walshTransform2D Fw sPlus sMinus *
          (binaryCharacter sPlus (finXor fun v => maskSide true (side v) (δ v)) *
            binaryCharacter sMinus (finXor fun v => maskSide false (side v) (δ v)) *
            ∏ v : Fin m, h v (δ v))) =
      ∑ yu : D → Bool, ∑ yw : D → Bool,
        ((2 : K) ^ Fintype.card D) ^ 2 *
          (Fu (xorVec yw (finXor fun v => maskSide false (side v) (δ v))) yu *
            Fw (xorVec yu (finXor fun v => maskSide true (side v) (δ v))) yw *
            ∏ v : Fin m, h v (δ v)) := by
    intro δ
    let dPlus : D → Bool := finXor fun v => maskSide true (side v) (δ v)
    let dMinus : D → Bool := finXor fun v => maskSide false (side v) (δ v)
    let wt : K := ∏ v : Fin m, h v (δ v)
    let A (yu yw sPlus : D → Bool) : K :=
      binaryCharacter (K := K) sPlus yu * binaryCharacter (K := K) sPlus dPlus *
        (∑ xw : D → Bool, binaryCharacter (K := K) sPlus xw * Fw xw yw)
    let B (yu yw sMinus : D → Bool) : K :=
      binaryCharacter (K := K) sMinus yw * binaryCharacter (K := K) sMinus dMinus *
        (∑ xu : D → Bool, binaryCharacter (K := K) sMinus xu * Fu xu yu)
    have hsplit : ∀ (sPlus sMinus : D → Bool),
        walshTransform2D Fu sMinus sPlus * walshTransform2D Fw sPlus sMinus *
          (binaryCharacter sPlus dPlus * binaryCharacter sMinus dMinus * wt) =
        ∑ yu : D → Bool, ∑ yw : D → Bool, A yu yw sPlus * B yu yw sMinus * wt := by
      intro sPlus sMinus
      rw [walshTransform2D_eq_sum_out Fu sMinus sPlus,
        walshTransform2D_eq_sum_out Fw sPlus sMinus]
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro yu _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro yw _
      dsimp [A, B]
      ring
    change (∑ sPlus : D → Bool, ∑ sMinus : D → Bool,
        walshTransform2D Fu sMinus sPlus * walshTransform2D Fw sPlus sMinus *
          (binaryCharacter sPlus dPlus * binaryCharacter sMinus dMinus * wt)) = _
    simp_rw [hsplit]
    have hcomm_y :
        (∑ sPlus : D → Bool, ∑ sMinus : D → Bool, ∑ yu : D → Bool, ∑ yw : D → Bool,
          A yu yw sPlus * B yu yw sMinus * wt) =
        ∑ yu : D → Bool, ∑ yw : D → Bool, ∑ sPlus : D → Bool, ∑ sMinus : D → Bool,
          A yu yw sPlus * B yu yw sMinus * wt := by
      conv_lhs =>
        arg 2; ext sPlus; arg 2; ext sMinus
        rw [← Fintype.sum_prod_type']
      conv_lhs =>
        arg 2; ext sPlus
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      rw [Fintype.sum_prod_type]
    rw [hcomm_y]
    apply Finset.sum_congr rfl
    intro yu _
    apply Finset.sum_congr rfl
    intro yw _
    have hsep :
        (∑ sPlus : D → Bool, ∑ sMinus : D → Bool, A yu yw sPlus * B yu yw sMinus * wt) =
        (∑ sPlus : D → Bool, A yu yw sPlus) * (∑ sMinus : D → Bool, B yu yw sMinus) * wt := by
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro sPlus _
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsep]
    have hA : (∑ sPlus : D → Bool, A yu yw sPlus) =
        (2 : K) ^ Fintype.card D * Fw (xorVec yu dPlus) yw :=
      walsh1D_shift_inversion (fun xw => Fw xw yw) yu dPlus
    have hB : (∑ sMinus : D → Bool, B yu yw sMinus) =
        (2 : K) ^ Fintype.card D * Fu (xorVec yw dMinus) yu :=
      walsh1D_shift_inversion (fun xu => Fu xu yu) yw dMinus
    rw [hA, hB]
    dsimp [dPlus, dMinus, wt]
    ring
  simp_rw [hfixed_δ]
  unfold twoHubContraction
  conv_lhs =>
    arg 2; ext δ
    rw [← Fintype.sum_prod_type']
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  dsimp only
  simp_rw [← Finset.mul_sum]

/-- **Two-Arbitrary-Hub Joint Walsh Contraction (`two_hub_joint_walsh_contraction`):**
Outside characteristic `2` (`(2 : K) ≠ 0`), opening two completely arbitrary `Q × Q` hub tables
`Fu, Fw` (`Q = 2^|D|`) while retaining cycle-difference tables `h v` (`v : Fin m`) at all
remaining vertices collapses the full contraction to a `Q × Q` frequency-pair sum over
`(sPlus, sMinus)` weighted by the joint non-hub gain
`∏_v walshTransform (h v) (selectSideFreq (side v) sPlus sMinus)`. -/
theorem two_hub_joint_walsh_contraction {K D : Type*} [Field K] [Fintype D] [DecidableEq D]
    {m : ℕ} (Fu Fw : (D → Bool) → (D → Bool) → K)
    (side : Fin m → D → Bool) (h : Fin m → (D → Bool) → K)
    (htwo : (2 : K) ≠ 0) :
    twoHubContraction Fu Fw side h =
      (((2 : K) ^ Fintype.card D) ^ 2)⁻¹ *
        ∑ sPlus : D → Bool, ∑ sMinus : D → Bool,
          walshTransform2D Fu sMinus sPlus *
            walshTransform2D Fw sPlus sMinus *
            ∏ v : Fin m, walshTransform (h v) (selectSideFreq (side v) sPlus sMinus) := by
  rw [two_hub_joint_walsh_contraction_scaled]
  have hQ2_ne : ((2 : K) ^ Fintype.card D) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (pow_ne_zero (Fintype.card D) htwo)
  rw [inv_mul_cancel_left₀ hQ2_ne]

/-- Two-hub spoke-length saving estimate: hub displacement `η = 2 / (9 √k)` saves at least `4k / 81`. -/
theorem two_hub_spoke_saving {k n w spokes : ℝ} (hk : 0 < k)
    (hnorm : (2 / 9 : ℝ) * k * Real.sqrt k ≤ w)
    (hspokes : spokes ≤ n - 2 * (2 / (9 * Real.sqrt k)) * w +
      k ^ 2 * (2 / (9 * Real.sqrt k)) ^ 2) :
    spokes ≤ n - 4 * k / 81 := by
  have hr : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hr2 : (Real.sqrt k) ^ 2 = k := Real.sq_sqrt hk.le
  calc
    spokes ≤ n - 2 * (2 / (9 * Real.sqrt k)) * w +
        k ^ 2 * (2 / (9 * Real.sqrt k)) ^ 2 := hspokes
    _ ≤ n - 2 * (2 / (9 * Real.sqrt k)) * ((2 / 9) * k * Real.sqrt k) +
        k ^ 2 * (2 / (9 * Real.sqrt k)) ^ 2 := by gcongr
    _ = n - 4 * k / 81 := by
      field_simp
      nlinarith [congrArg (fun x : ℝ => x * k) hr2]

/-- Quantitative two-hub Euclidean-price log-size inequality `(9/4) k^(3/2) (4ℓ/81 - W) ≤ logSize`. -/
theorem two_hub_log_size_comparison {k n ell width logSize : ℝ} (hk : 0 < k)
    (hprice : ell * n ≤ k * width + ell * (n - 4 * k / 81) +
      (4 / (9 * Real.sqrt k)) * logSize) :
    (9 / 4 : ℝ) * (k * Real.sqrt k) * (4 * ell / 81 - width) ≤ logSize := by
  have hr : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  have hdiv : k * (4 * ell / 81 - width) ≤ 4 * logSize / (9 * Real.sqrt k) := by
    have eqn : (4 / (9 * Real.sqrt k)) * logSize =
        4 * logSize / (9 * Real.sqrt k) := by ring
    rw [eqn] at hprice
    linarith
  have h := (le_div_iff₀ (by positivity : 0 < 9 * Real.sqrt k)).mp hdiv
  linarith

/-- **Sharpened Flat-Branch Two-Hub Log-Size Bound (`two_hub_log_size_at_width_threshold`):**
At width threshold `81 * width ≤ ell` (`ℓ = ⌈81 √(π ln(2k))⌉`), `logSize ≥ ell * k^(3/2) / 12`. -/
theorem two_hub_log_size_at_width_threshold {k n ell width logSize : ℝ} (hk : 0 < k)
    (hwidth : 81 * width ≤ ell)
    (hprice : ell * n ≤ k * width + ell * (n - 4 * k / 81) +
      (4 / (9 * Real.sqrt k)) * logSize) :
    ell * (k * Real.sqrt k) / 12 ≤ logSize := by
  have h := two_hub_log_size_comparison hk hprice
  have hw : ell / 12 ≤ (9 / 4 : ℝ) * (4 * ell / 81 - width) := by linarith
  have hw' := mul_le_mul_of_nonneg_right hw
    (show 0 ≤ k * Real.sqrt k by positivity)
  linarith

/-- **General `b`-Open-Hub Cycle-Arc Parameter Domain Scaling (`b_hub_cycle_arc_domain_card`):**
Partitioning each of `d` oriented Hamiltonian cycles into `b` constant-frequency arcs between `b`
open hub vertices parameterizes the flat-branch Walsh contraction over `Fin b → Fin d → Fin Q`,
whose cardinality equals `(Q^d)^b = Q_local^b` (`Q_local = Q^d`), generalizing `b = 2`. -/
theorem b_hub_cycle_arc_domain_card (Q b d : ℕ) :
    Fintype.card (Fin b → Fin d → Fin Q) = (Q ^ d) ^ b := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

end FlatBranchAndHubWidth

/-! ## Part 5: Sharper `25 k^2` Parabola Sidon Group-Convolution Masked Permanent Reduction -/

section ParabolaSidonMask

open Equiv Finset Fintype Polynomial

/-- Additive coordinate plane `F × F` hosting the parabola Sidon site set `s_i = (a_i, a_i^2)`. -/
abbrev ParabolaSites (F : Type*) := F × F

/-- Parabola site map `i ↦ (e i, (e i)^2)` into `ParabolaSites F`. -/
def parabolaSite {m F : Type*} [Semiring F] (e : m ↪ F) (i : m) : ParabolaSites F :=
  (e i, (e i) ^ 2)

theorem parabolaSite_injective {m F : Type*} [Semiring F] (e : m ↪ F) :
    Function.Injective (parabolaSite e) :=
  fun _ _ h => e.injective (congrArg Prod.fst h)

/-- **Parabola Sidon Ordered Off-Diagonal Difference Uniqueness
(`parabola_sidon_offdiag_injective`):**
Over every field `F` of characteristic `≠ 2` (`(2 : F) ≠ 0`), every nonzero difference
`(a - b, a^2 - b^2)` (`a ≠ b`) along the parabola `x ↦ (x, x^2)` uniquely determines both
endpoints `(a, b)`. -/
theorem parabola_sidon_offdiag_injective {F : Type*} [Field F] (htwo : (2 : F) ≠ 0)
    {a b c d : F} (hab : a ≠ b)
    (h1 : a - b = c - d) (h2 : a ^ 2 - b ^ 2 = c ^ 2 - d ^ 2) :
    a = c ∧ b = d := by
  have hs : a + b = c + d := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hab)
    calc
      (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      _ = c ^ 2 - d ^ 2 := h2
      _ = (c - d) * (c + d) := by ring
      _ = (a - b) * (c + d) := by rw [h1]
  have ha2 : (2 : F) * a = (2 : F) * c := by linear_combination h1 + hs
  have hb2 : (2 : F) * b = (2 : F) * d := by linear_combination hs - h1
  exact ⟨mul_left_cancel₀ htwo ha2, mul_left_cancel₀ htwo hb2⟩

/-- Ordered off-diagonal index pairs `(i, j)` with `i ≠ j`. -/
abbrev OffDiagPair (m : Type*) := { ij : m × m // ij.1 ≠ ij.2 }

/-- Off-diagonal parabola site difference `(i, j) ↦ s_i - s_j` in `ParabolaSites F`. -/
def parabolaDiffMap {m F : Type*} [Field F] (e : m ↪ F) (p : OffDiagPair m) : ParabolaSites F :=
  parabolaSite e p.1.1 - parabolaSite e p.1.2

private theorem parabolaDiffMap_ne_zero {m F : Type*} [Field F] (e : m ↪ F) (p : OffDiagPair m) :
    parabolaDiffMap e p ≠ 0 := by
  intro h0
  have hfst : e p.1.1 - e p.1.2 = 0 := congrArg Prod.fst h0
  exact p.2 (e.injective (sub_eq_zero.mp hfst))

private theorem parabolaDiffMap_injective {m F : Type*} [Field F] (htwo : (2 : F) ≠ 0)
    (e : m ↪ F) : Function.Injective (parabolaDiffMap e) := by
  intro p q h
  have hne : e p.1.1 ≠ e p.1.2 := fun he => p.2 (e.injective he)
  have h1 : e p.1.1 - e p.1.2 = e q.1.1 - e q.1.2 := congrArg Prod.fst h
  have h2 : (e p.1.1) ^ 2 - (e p.1.2) ^ 2 = (e q.1.1) ^ 2 - (e q.1.2) ^ 2 := congrArg Prod.snd h
  obtain ⟨ha, hb⟩ := parabola_sidon_offdiag_injective htwo hne h1 h2
  exact Subtype.ext (Prod.ext (e.injective ha) (e.injective hb))

/-- Unit-diagonal exposed matrix with division-free truncated geometric-series off-diagonal entries
`u * A_{i, j} * ∑_{l < k} (-u * A_{i, i})^l`. -/
def parabolaExposedMatrix {m S : Type*} [DecidableEq m] [CommRing S]
    (u : S) (k : ℕ) (A : Matrix m m S) : Matrix m m S :=
  fun i j => if i = j then 1 else u * A i j * ∑ l ∈ Finset.range k, (-u * A i i) ^ l

/-- Group-convolution kernel on `ParabolaSites F` valued in `R[X]` (where `X : R[X]` is the
auxiliary diagonal-restoration indeterminate `u`): `h(0) = 1` and
`h(s_i - s_j) = X * A_{i, j} * ∑_{l < |m|} (-X * A_{i, i})^l` for `i ≠ j`. -/
noncomputable def parabolaKernel {m F R : Type*} [Fintype m] [DecidableEq m]
    [Field F] [CommRing R] (e : m ↪ F) (A : Matrix m m R) (z : ParabolaSites F) : R[X] := by
  classical
  exact if z = 0 then 1
    else Function.extend (parabolaDiffMap e)
      (fun p : OffDiagPair m =>
        Polynomial.X * Polynomial.C (A p.1.1 p.1.2) *
          ∑ l ∈ Finset.range (Fintype.card m), (-Polynomial.X * Polynomial.C (A p.1.1 p.1.1)) ^ l)
      (fun _ => 0) z

/-- Group-convolution matrix `C(h)_{u, v} = parabolaKernel e A (u - v)` on `ParabolaSites F`. -/
noncomputable def parabolaConvolution {m F R : Type*} [Fintype m] [DecidableEq m]
    [Field F] [CommRing R] (e : m ↪ F) (A : Matrix m m R) :
    Matrix (ParabolaSites F) (ParabolaSites F) R[X] :=
  fun u v => parabolaKernel e A (u - v)

private theorem parabolaConvolution_exposed {m F R : Type*} [Fintype m] [DecidableEq m]
    [Field F] [CommRing R] (htwo : (2 : F) ≠ 0) (e : m ↪ F) (A : Matrix m m R) :
    (parabolaConvolution e A).submatrix (parabolaSite e) (parabolaSite e) =
      parabolaExposedMatrix (Polynomial.X : R[X]) (Fintype.card m)
        (fun i j => Polynomial.C (A i j)) := by
  funext i j
  by_cases hij : i = j
  · subst hij
    simp [Matrix.submatrix, parabolaConvolution, parabolaKernel, parabolaExposedMatrix]
  · let p : OffDiagPair m := ⟨(i, j), hij⟩
    have hdiff : parabolaSite e i - parabolaSite e j = parabolaDiffMap e p := rfl
    have hnz : parabolaDiffMap e p ≠ 0 := parabolaDiffMap_ne_zero e p
    have hext := (parabolaDiffMap_injective htwo e).extend_apply
      (fun q : OffDiagPair m =>
        Polynomial.X * Polynomial.C (A q.1.1 q.1.2) *
          ∑ l ∈ Finset.range (Fintype.card m), (-Polynomial.X * Polynomial.C (A q.1.1 q.1.1)) ^ l)
      (fun _ => (0 : R[X])) p
    dsimp [Matrix.submatrix_apply, parabolaConvolution, parabolaKernel, parabolaExposedMatrix]
    rw [hdiff, if_neg hnz, if_neg hij, hext]

/-- Partition of `ParabolaSites F` into the `|m|` exposed parabola sites `Sum.inl` and the
`|F|^2 - |m|` guarded background sites `Sum.inr`. -/
noncomputable def parabolaSiteOrder {m F : Type*} [Semiring F] (e : m ↪ F) :
    m ⊕ ((Set.range (parabolaSite e))ᶜ : Set (ParabolaSites F)) ≃ ParabolaSites F := by
  classical
  exact ((Equiv.ofInjective _ (parabolaSite_injective e)).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range (parabolaSite e)))

private def PolyEqUpTo {R : Type*} [CommRing R] (n : ℕ) (f g : R[X]) : Prop :=
  ∀ d ≤ n, f.coeff d = g.coeff d

private theorem polyEqUpTo_refl {R : Type*} [CommRing R] (n : ℕ) (f : R[X]) :
    PolyEqUpTo n f f :=
  fun _ _ => rfl

private theorem polyEqUpTo_add {R : Type*} [CommRing R] {n : ℕ} {f₁ g₁ f₂ g₂ : R[X]}
    (h1 : PolyEqUpTo n f₁ g₁) (h2 : PolyEqUpTo n f₂ g₂) :
    PolyEqUpTo n (f₁ + f₂) (g₁ + g₂) := by
  intro d hd
  rw [Polynomial.coeff_add, Polynomial.coeff_add, h1 d hd, h2 d hd]

private theorem polyEqUpTo_mul {R : Type*} [CommRing R] {n : ℕ} {f₁ g₁ f₂ g₂ : R[X]}
    (h1 : PolyEqUpTo n f₁ g₁) (h2 : PolyEqUpTo n f₂ g₂) :
    PolyEqUpTo n (f₁ * f₂) (g₁ * g₂) := by
  intro d hd
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro uv huv
  have hsum : uv.1 + uv.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp huv
  rw [h1 uv.1 (by omega), h2 uv.2 (by omega)]

private theorem polyEqUpTo_finset_sum {R ι : Type*} [CommRing R] {n : ℕ}
    (s : Finset ι) (f g : ι → R[X]) (hfg : ∀ i ∈ s, PolyEqUpTo n (f i) (g i)) :
    PolyEqUpTo n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyEqUpTo_refl]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact polyEqUpTo_add (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))

private theorem polyEqUpTo_finset_prod {R ι : Type*} [CommRing R] {n : ℕ}
    (s : Finset ι) (f g : ι → R[X]) (hfg : ∀ i ∈ s, PolyEqUpTo n (f i) (g i)) :
    PolyEqUpTo n (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyEqUpTo_refl]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact polyEqUpTo_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))

private theorem one_add_mul_alt_geom_sum {S : Type*} [CommRing S] (z : S) (n : ℕ) :
    (1 + z) * (∑ l ∈ Finset.range n, (-z) ^ l) = 1 - (-z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem normalize_offdiag_polyEqUpTo {R : Type*} [CommRing R] (n : ℕ) (a b : R) :
    PolyEqUpTo n
      ((1 + Polynomial.X * Polynomial.C a) *
        (Polynomial.X * Polynomial.C b *
          ∑ l ∈ Finset.range n, (-Polynomial.X * Polynomial.C a) ^ l))
      (Polynomial.C b * Polynomial.X) := by
  have hgeom := one_add_mul_alt_geom_sum (Polynomial.X * Polynomial.C a) n
  have hid :
      (1 + Polynomial.X * Polynomial.C a) *
        (Polynomial.X * Polynomial.C b *
          ∑ l ∈ Finset.range n, (-Polynomial.X * Polynomial.C a) ^ l) =
      Polynomial.C b * Polynomial.X -
        Polynomial.X ^ (n + 1) * (Polynomial.C b * (-Polynomial.C a) ^ n) := by
    calc
      (1 + Polynomial.X * Polynomial.C a) *
          (Polynomial.X * Polynomial.C b *
            ∑ l ∈ Finset.range n, (-Polynomial.X * Polynomial.C a) ^ l)
        = Polynomial.X * Polynomial.C b *
            ((1 + Polynomial.X * Polynomial.C a) *
              ∑ l ∈ Finset.range n, (-Polynomial.X * Polynomial.C a) ^ l) := by ring
      _ = Polynomial.X * Polynomial.C b * (1 - (-Polynomial.X * Polynomial.C a) ^ n) := by
          have hneg1 : -Polynomial.X * Polynomial.C a = -(Polynomial.X * Polynomial.C a) := by ring
          rw [hneg1, hgeom]
      _ = Polynomial.C b * Polynomial.X -
            Polynomial.X * Polynomial.C b * (Polynomial.X * (-Polynomial.C a)) ^ n := by
          have hneg : -Polynomial.X * Polynomial.C a = Polynomial.X * (-Polynomial.C a) := by ring
          rw [hneg]
          ring
      _ = Polynomial.C b * Polynomial.X -
            Polynomial.X ^ (n + 1) * (Polynomial.C b * (-Polynomial.C a) ^ n) := by
          rw [mul_pow, pow_succ]
          ring
  intro d hd
  rw [hid, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
  have hnot : ¬ (n + 1 ≤ d) := by omega
  simp [hnot]

/-- Top degree-`|ι|` coefficient extraction for an arbitrary affine matrix pencil `B + t • D`
over any `CommSemiring R`. -/
private theorem pencil_top_permanent_coeff {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] (B D : Matrix ι ι R) :
    ((Matrix.of fun i j : ι =>
      Polynomial.C (B i j) + Polynomial.C (D i j) * Polynomial.X).permanent).coeff
      (Fintype.card ι) = D.permanent := by
  classical
  rw [Matrix.permanent, Polynomial.finsetSum_coeff, Matrix.permanent]
  apply Finset.sum_congr rfl
  intro σ _
  let p : ι → R[X] := fun i =>
    Polynomial.C (B (σ i) i) + Polynomial.C (D (σ i) i) * Polynomial.X
  have hp (i : ι) : (p i).natDegree ≤ 1 := by
    dsimp [p]
    rw [Polynomial.natDegree_C_add]
    exact Polynomial.natDegree_mul_le.trans (by simpa using (Polynomial.natDegree_X_le (R := R)))
  have htop := Polynomial.coeff_prod_of_natDegree_le (s := (Finset.univ : Finset ι))
    p 1 (fun i _ => hp i)
  simpa [p, Polynomial.coeff_add] using htop

private theorem parabola_exposed_normalized_coeff {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] (A : Matrix m m R) :
    ((∏ i : m, (1 + Polynomial.X * Polynomial.C (A i i))) *
      (parabolaExposedMatrix (Polynomial.X : R[X]) (Fintype.card m)
        (fun i j => Polynomial.C (A i j))).permanent).coeff (Fintype.card m) = A.permanent := by
  classical
  let n := Fintype.card m
  let P : Matrix m m R[X] := Matrix.of fun i j =>
    Polynomial.C ((1 : Matrix m m R) i j) + Polynomial.C (A i j) * Polynomial.X
  have hcongr :
      PolyEqUpTo n
        ((∏ i : m, (1 + Polynomial.X * Polynomial.C (A i i))) *
          (parabolaExposedMatrix (Polynomial.X : R[X]) n
            (fun i j => Polynomial.C (A i j))).permanent)
        P.permanent := by
    rw [Matrix.permanent, Matrix.permanent, Finset.mul_sum]
    apply polyEqUpTo_finset_sum
    intro σ _
    rw [← Equiv.prod_comp σ (fun i : m => 1 + Polynomial.X * Polynomial.C (A i i)),
      ← Finset.prod_mul_distrib]
    apply polyEqUpTo_finset_prod
    intro i _
    by_cases hi : σ i = i
    · rw [hi]
      have hdiag :
          (1 + Polynomial.X * Polynomial.C (A i i)) *
            parabolaExposedMatrix (Polynomial.X : R[X]) n
              (fun a b => Polynomial.C (A a b)) i i =
          P i i := by
        simp only [parabolaExposedMatrix, P, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, map_one]
        ring
      rw [hdiag]
      exact polyEqUpTo_refl n _
    · simp only [parabolaExposedMatrix, P, Matrix.of_apply, Matrix.one_apply,
        if_neg hi, map_zero, zero_add]
      exact normalize_offdiag_polyEqUpTo n (A (σ i) (σ i)) (A (σ i) i)
  exact (hcongr n le_rfl).trans (pencil_top_permanent_coeff (1 : Matrix m m R) A)

open Classical in
/-- **Parabola Sidon Group-Convolution Masked Permanent Extraction
(`parabola_sidon_masked_permanent_exact`):**
Over every finite field `F` with `(2 : F) ≠ 0` and every `CommRing R` (independent of `F`,
including characteristic `5`), exposing only the `|m|` parabola sites `s_i = (e i, (e i)^2)` in
`ParabolaSites F = F × F` and applying one fixed diagonal guard outside those `|m|` sites recovers
`A.permanent` identically via `[u^|m|] (∏_i (1 + u A_{i, i}) * [t^(|F|^2 - |m|)] per(C(h) + t D))`. -/
theorem parabola_sidon_masked_permanent_exact {m F R : Type*} [Fintype m] [DecidableEq m]
    [Field F] [Fintype F] [CommRing R] (htwo : (2 : F) ≠ 0) (e : m ↪ F) (A : Matrix m m R) :
    ((∏ i : m, (1 + Polynomial.X * Polynomial.C (A i i))) *
      ((guardedMatrix
        ((parabolaConvolution e A).submatrix
          (parabolaSiteOrder e) (parabolaSiteOrder e))).permanent.coeff
        (Fintype.card (ParabolaSites F) - Fintype.card m))).coeff (Fintype.card m) =
      A.permanent := by
  classical
  have hcard := Fintype.card_congr (parabolaSiteOrder e)
  rw [Fintype.card_sum] at hcard
  have hexponent : Fintype.card (ParabolaSites F) - Fintype.card m =
      Fintype.card ((Set.range (parabolaSite e))ᶜ : Set (ParabolaSites F)) := by omega
  rw [hexponent, coeff_permanent_guarded]
  have hsub :
      ((parabolaConvolution e A).submatrix
        (parabolaSiteOrder e) (parabolaSiteOrder e)).submatrix Sum.inl Sum.inl =
      parabolaExposedMatrix (Polynomial.X : R[X]) (Fintype.card m)
        (fun i j => Polynomial.C (A i j)) := by
    change (parabolaConvolution e A).submatrix (parabolaSite e) (parabolaSite e) = _
    exact parabolaConvolution_exposed htwo e A
  rw [hsub]
  exact parabola_exposed_normalized_coeff A

instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Finite characteristic-5 coordinate field `𝔽_{5^r}` (`r = ⌊log_5 k⌋ + 1`) of order `5^r ≤ 5 k`. -/
abbrev ParabolaField5 (k : ℕ) := GaloisField 5 (Nat.log 5 k + 1)

noncomputable instance instFintypeParabolaField5 (k : ℕ) : Fintype (ParabolaField5 k) :=
  Fintype.ofFinite (ParabolaField5 k)

private theorem card_parabolaField5 (k : ℕ) :
    Fintype.card (ParabolaField5 k) = 5 ^ (Nat.log 5 k + 1) := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card 5 (Nat.log 5 k + 1) (Nat.succ_ne_zero (Nat.log 5 k))

private theorem two_ne_zero_parabolaField5 (k : ℕ) : (2 : ParabolaField5 k) ≠ 0 := by
  intro h2
  have h5 : (5 : ParabolaField5 k) = 0 := CharP.cast_eq_zero (ParabolaField5 k) 5
  have h1 : (1 : ParabolaField5 k) = 0 := by
    calc
      (1 : ParabolaField5 k) = 3 * (2 : ParabolaField5 k) - (5 : ParabolaField5 k) := by norm_num
      _ = 3 * 0 - 0 := by rw [h2, h5]
      _ = 0 := by ring
  exact one_ne_zero h1


open Classical in
/-- **Characteristic-5 Frobenius Collapse on Unmasked Parabola Sites
(`parabola_sidon_unmasked_char5_frobenius`):**
Because the additive group `ParabolaSites (ParabolaField5 k) = (𝔽_{5^r})^2` is an elementary abelian
`5`-group, over every commutative ring `R` of characteristic `5` the unmasked group convolution
still collapses to `(∑ x, h x)^|ParabolaSites (ParabolaField5 k)|`. -/
theorem parabola_sidon_unmasked_char5_frobenius {R : Type*} [CommRing R] [CharP R 5] (k : ℕ)
    (h : ParabolaSites (ParabolaField5 k) → R) :
    (Matrix.of fun (y x : ParabolaSites (ParabolaField5 k)) => h (y - x)).permanent =
      (∑ x, h x) ^ Fintype.card (ParabolaSites (ParabolaField5 k)) := by
  classical
  let A := ParabolaSites (ParabolaField5 k)
  have hG : IsPGroup 5 (Multiplicative A) := ZModModule.isPGroup_multiplicative 5 A
  have main := permanent_regular_pgroup hG (fun x : Multiplicative A => h x.toAdd)
  have hcard : Fintype.card (Multiplicative A) = Fintype.card A :=
    Fintype.card_congr (Multiplicative.toAdd : Multiplicative A ≃ A)
  have hsum : (∑ x : Multiplicative A, h x.toAdd) = ∑ x : A, h x :=
    Equiv.sum_comp (Multiplicative.toAdd : Multiplicative A ≃ A) h
  have hsub :
      (Matrix.of fun (y x : ParabolaSites (ParabolaField5 k)) => h (y - x)) =
        (regularKernel (fun x : Multiplicative A => h x.toAdd)).submatrix
          (Multiplicative.ofAdd : A ≃ Multiplicative A)
          (Multiplicative.ofAdd : A ≃ Multiplicative A) := by
    ext y x
    dsimp [Matrix.submatrix, regularKernel]
    change h (y - x) = h (-x + y)
    rw [sub_eq_add_neg, add_comm]
  rw [hsub, permanent_submatrix_equiv, main, hcard, hsum]

open Classical in
/-- Fixed-parabola masked permanent recovery predicate over any `CommRing S` and field `F`. -/
def RecoversParabolaMaskedPermanent {m F : Type*} [Fintype m] [DecidableEq m]
    [Field F] [Fintype F] (S : Type*) [CommRing S] (e : m ↪ F) : Prop :=
  ∀ A : Matrix m m S,
    ((∏ i : m, (1 + Polynomial.X * Polynomial.C (A i i))) *
      ((guardedMatrix
        ((parabolaConvolution e A).submatrix
          (parabolaSiteOrder e) (parabolaSiteOrder e))).permanent.coeff
        (Fintype.card (ParabolaSites F) - Fintype.card m))).coeff (Fintype.card m) =
      A.permanent

/-- **Sharper `25 k^2` Characteristic-5 Parabola Sidon Masked-Permanent Reduction
(`parabola_sidon_masked_permanent_order_bound`):**
For every `k ≠ 0` and every `CommRing S` (including characteristic `5`), there exists a fixed
embedding `e : Fin k ↪ ParabolaField5 k` into the elementary abelian `5`-group
`ParabolaSites (ParabolaField5 k) = (𝔽_{5^r})^2` of order `≤ 25 * k^2` (strictly `5×` smaller than
`RouteSites (Base5Digits k)` at every `k`) that extracts `A.permanent` for every `k × k` matrix
`A : Matrix (Fin k) (Fin k) S`. -/
theorem parabola_sidon_masked_permanent_order_bound (S : Type*) [CommRing S] (k : ℕ) (hk : k ≠ 0) :
    ∃ e : Fin k ↪ ParabolaField5 k,
      Fintype.card (ParabolaSites (ParabolaField5 k)) ≤ 25 * k ^ 2 ∧
      5 * Fintype.card (ParabolaSites (ParabolaField5 k)) =
        Fintype.card (RouteSites (Base5Digits k)) ∧
      RecoversParabolaMaskedPermanent S e := by
  have hcardF : Fintype.card (ParabolaField5 k) = 5 ^ (Nat.log 5 k + 1) := card_parabolaField5 k
  have hemb : Nonempty (Fin k ↪ ParabolaField5 k) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, hcardF]
    exact (Nat.lt_pow_succ_log_self (b := 5) (by decide) k).le
  obtain ⟨e⟩ := hemb
  have hbound : 5 ^ (Nat.log 5 k + 1) ≤ k * 5 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 5 hk)
  have hsites_eq : Fintype.card (ParabolaSites (ParabolaField5 k)) =
      (5 ^ (Nat.log 5 k + 1)) ^ 2 := by
    rw [Fintype.card_prod, hcardF, sq]
  have hsites_le : Fintype.card (ParabolaSites (ParabolaField5 k)) ≤ 25 * k ^ 2 := by
    calc
      Fintype.card (ParabolaSites (ParabolaField5 k)) = (5 ^ (Nat.log 5 k + 1)) ^ 2 := hsites_eq
      _ ≤ (k * 5) ^ 2 := Nat.pow_le_pow_left hbound 2
      _ = 25 * k ^ 2 := by ring
  have hratio : 5 * Fintype.card (ParabolaSites (ParabolaField5 k)) =
      Fintype.card (RouteSites (Base5Digits k)) := by
    rw [hsites_eq]
    simp [RouteSites, Base5Digits]
    ring
  exact ⟨e, hsites_le, hratio,
    fun A => parabola_sidon_masked_permanent_exact (two_ne_zero_parabolaField5 k) e A⟩

end ParabolaSidonMask

/-! ## Part 6: Universal Degree-3 Port-Connector Bipartite Permanent Embedding (`N = 2 n^2 - n`) -/

section Degree3PortConnectorPermanent

open Equiv Finset Fintype Polynomial

/-- Row and column index type `(Fin n × Fin n) ⊕ (Fin n × Fin (n - 1))` of the universal
degree-3 bipartite port-connector graph of order `2 n^2 - n` (`n^2` external ports `Sum.inl (i, j)`
plus `n * (n - 1)` internal degree-2 chain connectors `Sum.inr (i, k)`). -/
abbrev PortIdx (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin (n - 1))

/-- Universal degree-3 sparse port-connector matrix `E(X)` of order `2 n^2 - n` over any
`CommSemiring R`:
- external port `Sum.inl (i, j)` (row path `i`, port `j`) connects to `Sum.inl (j, i)` (column path
  `j`, port `i`) with weight `X i j`;
- row connector `Sum.inr (i, k)` connects to adjacent row ports `Sum.inl (i, k)` and
  `Sum.inl (i, k + 1)` with weight `1`;
- column connector `Sum.inr (j, k)` connects to adjacent column ports `Sum.inl (j, k)` and
  `Sum.inl (j, k + 1)` with weight `1`. -/
def portConnectorMatrix {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) : Matrix (PortIdx n) (PortIdx n) R
  | .inl (i, j), .inl (j', i') => if j' = j ∧ i' = i then X i j else 0
  | .inl (i, j), .inr (i', k) =>
      if i' = i ∧ (j.val = k.val ∨ j.val = k.val + 1) then 1 else 0
  | .inr (j, k), .inl (j', i') =>
      if j' = j ∧ (i'.val = k.val ∨ i'.val = k.val + 1) then 1 else 0
  | .inr _, .inr _ => 0

private theorem portConnectorMatrix_transpose {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) :
    (portConnectorMatrix X).transpose = portConnectorMatrix X.transpose := by
  ext (⟨i, j⟩ | ⟨i, k⟩) (⟨j', i'⟩ | ⟨i', k'⟩)
  · dsimp [Matrix.transpose_apply, portConnectorMatrix]
    by_cases h : j' = j ∧ i' = i
    · rcases h with ⟨rfl, rfl⟩
      simp
    · have h' : ¬ (i = i' ∧ j = j') := fun ⟨hi, hj⟩ => h ⟨hj.symm, hi.symm⟩
      rw [if_neg h', if_neg h]
  · dsimp [Matrix.transpose_apply, portConnectorMatrix]
    by_cases hi : i = i'
    · subst hi; rfl
    · have hi' : i' ≠ i := Ne.symm hi
      simp [hi, hi']
  · dsimp [Matrix.transpose_apply, portConnectorMatrix]
    by_cases hj : i = j'
    · subst hj; rfl
    · have hj' : j' ≠ i := Ne.symm hj
      simp [hj, hj']
  · rfl

private theorem portIdx_card (n : ℕ) : Fintype.card (PortIdx n) = 2 * n ^ 2 - n := by
  rcases n with _ | m
  · simp [PortIdx]
  · simp only [PortIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Nat.add_sub_cancel]
    have hsplit : 2 * (m + 1) ^ 2 = ((m + 1) * (m + 1) + (m + 1) * m) + (m + 1) := by ring
    omega

open Classical in
private theorem portConnectorMatrix_row_deg_le_three {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (u : PortIdx n) :
    (Finset.univ.filter (fun v : PortIdx n => portConnectorMatrix X u v ≠ 0)).card ≤ 3 := by
  rcases n with _ | m
  · exact Fin.elim0 (match u with | .inl p => p.1 | .inr p => p.1)
  · cases u with
    | inr jk =>
      rcases jk with ⟨j, k⟩
      let v0 : PortIdx (m + 1) := .inl (j, ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩)
      let v1 : PortIdx (m + 1) := .inl (j, ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)
      have hsub : Finset.univ.filter (fun v : PortIdx (m + 1) =>
          portConnectorMatrix X (.inr (j, k)) v ≠ 0) ⊆ ({v0, v1} : Finset (PortIdx (m + 1))) := by
        intro v hv
        have hne : portConnectorMatrix X (.inr (j, k)) v ≠ 0 := (Finset.mem_filter.mp hv).2
        cases v with
        | inr _ => exact False.elim (hne rfl)
        | inl ji =>
          rcases ji with ⟨j', i'⟩
          have hcond : j' = j ∧ (i'.val = k.val ∨ i'.val = k.val + 1) := by
            by_contra hnot
            simp [portConnectorMatrix, hnot] at hne
          rcases hcond with ⟨hj', hi0 | hi1⟩
          · subst hj'
            have hi' : i' = ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext hi0
            subst hi'
            simp [v0]
          · subst hj'
            have hi' : i' = ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩ := Fin.ext hi1
            subst hi'
            simp [v1]
      have hcard2 : ({v0, v1} : Finset (PortIdx (m + 1))).card ≤ 2 := by
        calc
          ({v0, v1} : Finset (PortIdx (m + 1))).card ≤ ({v1} : Finset (PortIdx (m + 1))).card + 1 :=
            Finset.card_insert_le v0 {v1}
          _ = 2 := by simp
      exact (Finset.card_le_card hsub).trans (by omega)
    | inl ij =>
      rcases ij with ⟨i, j⟩
      let sConn : Finset (Fin m) :=
        Finset.univ.filter (fun k : Fin m => j.val = k.val ∨ j.val = k.val + 1)
      have hsConn_card : sConn.card ≤ 2 := by
        have himg_sub : sConn.image Fin.val ⊆ ({j.val, j.val - 1} : Finset ℕ) := by
          intro x hx
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
          have hcond := (Finset.mem_filter.mp hk).2
          rw [Finset.mem_insert, Finset.mem_singleton]
          omega
        calc
          sConn.card = (sConn.image Fin.val).card :=
            (Finset.card_image_of_injective sConn Fin.val_injective).symm
          _ ≤ ({j.val, j.val - 1} : Finset ℕ).card := Finset.card_le_card himg_sub
          _ ≤ ({j.val - 1} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
      let cand : Finset (PortIdx (m + 1)) :=
        insert (.inl (j, i)) (sConn.image (fun k : Fin m => (Sum.inr (i, k) : PortIdx (m + 1))))
      have hsub : Finset.univ.filter (fun v : PortIdx (m + 1) =>
          portConnectorMatrix X (.inl (i, j)) v ≠ 0) ⊆ cand := by
        intro v hv
        have hne : portConnectorMatrix X (.inl (i, j)) v ≠ 0 := (Finset.mem_filter.mp hv).2
        cases v with
        | inl ji =>
          rcases ji with ⟨j', i'⟩
          have hcond : j' = j ∧ i' = i := by
            by_contra hnot
            simp [portConnectorMatrix, hnot] at hne
          rcases hcond with ⟨hj', hi'⟩
          subst hj'; subst hi'
          exact Finset.mem_insert_self _ _
        | inr ik =>
          rcases ik with ⟨i', k⟩
          have hcond : i' = i ∧ (j.val = k.val ∨ j.val = k.val + 1) := by
            by_contra hnot
            simp [portConnectorMatrix, hnot] at hne
          rcases hcond with ⟨hi', hkcond⟩
          subst hi'
          apply Finset.mem_insert_of_mem
          exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkcond⟩, rfl⟩
      calc
        (Finset.univ.filter (fun v : PortIdx (m + 1) =>
          portConnectorMatrix X (.inl (i, j)) v ≠ 0)).card ≤ cand.card :=
            Finset.card_le_card hsub
        _ ≤ (sConn.image (fun k : Fin m => (Sum.inr (i, k) : PortIdx (m + 1)))).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ sConn.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ 3 := by omega

open Classical in
/-- **Universal Degree-3 Port-Connector Matrix Order & Sparsity Bound
(`portConnectorMatrix_order_and_degree_le_three`):**
For every `n : ℕ`, every `CommSemiring R`, and every `n × n` matrix `X : Matrix (Fin n) (Fin n) R`,
`portConnectorMatrix X` has order `2 * n^2 - n` and at most `3` nonzero entries in every row and
in every column. -/
theorem portConnectorMatrix_order_and_degree_le_three {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) :
    Fintype.card (PortIdx n) = 2 * n ^ 2 - n ∧
    (∀ u : PortIdx n,
      (Finset.univ.filter (fun v : PortIdx n => portConnectorMatrix X u v ≠ 0)).card ≤ 3) ∧
    (∀ v : PortIdx n,
      (Finset.univ.filter (fun u : PortIdx n => portConnectorMatrix X u v ≠ 0)).card ≤ 3) := by
  refine ⟨portIdx_card n, portConnectorMatrix_row_deg_le_three X, ?_⟩
  intro v
  have hcol :
      (Finset.univ.filter (fun u : PortIdx n => portConnectorMatrix X u v ≠ 0)) =
      (Finset.univ.filter (fun u : PortIdx n => portConnectorMatrix X.transpose v u ≠ 0)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ← portConnectorMatrix_transpose X, Matrix.transpose_apply]
  rw [hcol]
  exact portConnectorMatrix_row_deg_le_three X.transpose v

private def portHole {m : ℕ} (hole : Fin (m + 1)) (k : Fin m) : Fin (m + 1) :=
  if k.val < hole.val then ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
  else ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩

private theorem portHole_ne {m : ℕ} (hole : Fin (m + 1)) (k : Fin m) :
    portHole hole k ≠ hole := by
  unfold portHole
  split_ifs with hlt <;> intro heq <;> have hv := congrArg Fin.val heq <;> dsimp at hv <;> omega

private theorem portHole_step {m : ℕ} (hole : Fin (m + 1)) (k : Fin m) :
    (portHole hole k).val = k.val ∨ (portHole hole k).val = k.val + 1 := by
  unfold portHole
  split_ifs <;> simp

private theorem portHole_surj {m : ℕ} (hole p : Fin (m + 1)) (hp : p ≠ hole) :
    ∃ k : Fin m, portHole hole k = p := by
  have hpv : p.val ≠ hole.val := fun h => hp (Fin.ext h)
  by_cases hlt : p.val < hole.val
  · have hpm : p.val < m := by have := hole.isLt; omega
    refine ⟨⟨p.val, hpm⟩, ?_⟩
    unfold portHole
    simp [hlt]
  · have hpm : p.val - 1 < m := by have := p.isLt; omega
    refine ⟨⟨p.val - 1, hpm⟩, ?_⟩
    unfold portHole
    have hnot : ¬ (p.val - 1 < hole.val) := by omega
    rw [if_neg hnot]
    apply Fin.ext
    dsimp
    omega

private theorem portHole_forced {m : ℕ} (hole : Fin (m + 1)) (f : Fin m → Fin (m + 1))
    (hstep : ∀ k : Fin m, (f k).val = k.val ∨ (f k).val = k.val + 1)
    (hinj : Function.Injective f)
    (havoid : ∀ k : Fin m, f k ≠ hole) (k : Fin m) :
    f k = portHole hole k := by
  have propagate : ∀ (s d : ℕ) (hbound : s + d < m),
      (f ⟨s, by omega⟩).val = s + 1 → (f ⟨s + d, hbound⟩).val = s + d + 1 := by
    intro s d
    induction d with
    | zero =>
      intro hbound hstart
      simpa using hstart
    | succ d ih =>
      intro hbound hstart
      have hprev := ih (by omega) hstart
      rcases hstep ⟨s + (d + 1), hbound⟩ with hleft | hright
      · dsimp at hprev hleft
        have heq : f ⟨s + d, by omega⟩ = f ⟨s + (d + 1), hbound⟩ := by
          apply Fin.ext
          omega
        have hidx := congrArg Fin.val (hinj heq)
        dsimp at hidx
        omega
      · exact hright
  apply Fin.ext
  unfold portHole
  split_ifs with hlt
  · dsimp
    rcases hstep k with hleft | hright
    · exact hleft
    · let gap : ℕ := hole.val - 1 - k.val
      have hbound : k.val + gap < m := by have := hole.isLt; dsimp [gap]; omega
      have hprop := propagate k.val gap hbound (by simpa using hright)
      have hhit : f ⟨k.val + gap, hbound⟩ = hole := by
        apply Fin.ext
        dsimp [gap] at hprop ⊢
        omega
      exact False.elim (havoid ⟨k.val + gap, hbound⟩ hhit)
  · dsimp
    have hhm : hole.val < m := by have := k.isLt; omega
    have hfirst : (f ⟨hole.val, hhm⟩).val = hole.val + 1 := by
      rcases hstep ⟨hole.val, hhm⟩ with hleft | hright
      · exact False.elim (havoid ⟨hole.val, hhm⟩ (Fin.ext hleft))
      · exact hright
    have hprop := propagate hole.val (k.val - hole.val) (by have := k.isLt; omega) hfirst
    have hk_eq : (⟨hole.val + (k.val - hole.val), by have := k.isLt; omega⟩ : Fin m) = k := by
      apply Fin.ext
      dsimp
      omega
    rw [hk_eq] at hprop
    omega

private abbrev PortTriple (m : ℕ) :=
  Fin (m + 1) ⊕ (Fin (m + 1) × Fin m) ⊕ (Fin (m + 1) × Fin m)

private def colDecompMap {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    PortTriple m → PortIdx (m + 1)
  | .inl i => .inl (π i, i)
  | .inr (.inl (j, k)) => .inl (j, portHole (π.symm j) k)
  | .inr (.inr (i, k)) => .inr (i, k)

private def rowTargetMap {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    PortTriple m → PortIdx (m + 1)
  | .inl i => .inl (i, π i)
  | .inr (.inl (j, k)) => .inr (j, k)
  | .inr (.inr (i, k)) => .inl (i, portHole (π i) k)

private noncomputable def colDecompEquiv {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    PortTriple m ≃ PortIdx (m + 1) := by
  apply Equiv.ofBijective (colDecompMap π)
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_, ?_⟩
  · intro c
    cases c with
    | inr ik => exact ⟨.inr (.inr ik), rfl⟩
    | inl ji =>
      rcases ji with ⟨j, i⟩
      by_cases hi : i = π.symm j
      · subst hi
        exact ⟨.inl (π.symm j), by simp [colDecompMap]⟩
      · obtain ⟨k, hk⟩ := portHole_surj (π.symm j) i hi
        exact ⟨.inr (.inl (j, k)), by simp [colDecompMap, hk]⟩
  · simp [PortTriple, PortIdx]
    ring

private noncomputable def rowTargetEquiv {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    PortTriple m ≃ PortIdx (m + 1) := by
  apply Equiv.ofBijective (rowTargetMap π)
  rw [Fintype.bijective_iff_surjective_and_card]
  refine ⟨?_, ?_⟩
  · intro r
    cases r with
    | inr jk => exact ⟨.inr (.inl jk), rfl⟩
    | inl ij =>
      rcases ij with ⟨i, j⟩
      by_cases hj : j = π i
      · subst hj
        exact ⟨.inl i, by simp [rowTargetMap]⟩
      · obtain ⟨k, hk⟩ := portHole_surj (π i) j hj
        exact ⟨.inr (.inr (i, k)), by simp [rowTargetMap, hk]⟩
  · simp [PortTriple, PortIdx]
    ring

private noncomputable def embedPortPerm {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    Equiv.Perm (PortIdx (m + 1)) :=
  (colDecompEquiv π).symm.trans (rowTargetEquiv π)

private theorem embedPortPerm_colDecomp {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (t : PortTriple m) :
    embedPortPerm π (colDecompEquiv π t) = rowTargetMap π t := by
  unfold embedPortPerm
  change rowTargetEquiv π ((colDecompEquiv π).symm (colDecompEquiv π t)) = rowTargetMap π t
  rw [Equiv.symm_apply_apply]
  rfl

private theorem embedPortPerm_injective {m : ℕ} :
    Function.Injective (embedPortPerm (m := m)) := by
  intro π₁ π₂ heq
  apply Equiv.ext
  intro i
  have h1 : embedPortPerm π₁ (.inl (π₁ i, i)) = .inl (i, π₁ i) :=
    embedPortPerm_colDecomp π₁ (.inl i)
  have h2 : embedPortPerm π₂ (.inl (π₁ i, i)) = .inl (i, π₁ i) := by
    rw [← heq]
    exact h1
  obtain ⟨t, ht⟩ := (colDecompEquiv π₂).surjective (.inl (π₁ i, i))
  have ht_val : colDecompMap π₂ t = .inl (π₁ i, i) := ht
  rw [← ht, embedPortPerm_colDecomp π₂ t] at h2
  rcases t with i' | (⟨j', k'⟩ | ⟨i', k'⟩)
  · dsimp [colDecompMap, rowTargetMap] at ht_val h2
    have hi' : i' = i := (Prod.mk.inj (Sum.inl.inj ht_val)).2
    subst hi'
    exact (Prod.mk.inj (Sum.inl.inj ht_val)).1.symm
  · dsimp [rowTargetMap] at h2
    cases h2
  · dsimp [colDecompMap] at ht_val
    cases ht_val

private def portGraphAdj {m : ℕ} : PortIdx (m + 1) → PortIdx (m + 1) → Prop
  | .inl (i, j), .inl (j', i') => j' = j ∧ i' = i
  | .inl (i, j), .inr (i', k) => i' = i ∧ (j.val = k.val ∨ j.val = k.val + 1)
  | .inr (j, k), .inl (j', i') => j' = j ∧ (i'.val = k.val ∨ i'.val = k.val + 1)
  | .inr _, .inr _ => False

private theorem portConnectorMatrix_eq_zero_of_not_adj {R : Type*} [CommSemiring R] {m : ℕ}
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (r c : PortIdx (m + 1))
    (h : ¬ portGraphAdj r c) :
    portConnectorMatrix X r c = 0 := by
  rcases r with ⟨i, j⟩ | ⟨j, k⟩ <;> rcases c with ⟨j', i'⟩ | ⟨i', k'⟩
  · dsimp [portGraphAdj] at h
    simp [portConnectorMatrix, h]
  · dsimp [portGraphAdj] at h
    simp [portConnectorMatrix, h]
  · dsimp [portGraphAdj] at h
    simp [portConnectorMatrix, h]
  · rfl

private theorem embedPortPerm_prod_weight {R : Type*} [CommSemiring R] {m : ℕ}
    (X : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (π : Equiv.Perm (Fin (m + 1))) :
    (∏ c : PortIdx (m + 1), portConnectorMatrix X (embedPortPerm π c) c) =
      ∏ i : Fin (m + 1), X i (π i) := by
  rw [← Equiv.prod_comp (colDecompEquiv π)
    (fun c => portConnectorMatrix X (embedPortPerm π c) c)]
  simp_rw [embedPortPerm_colDecomp]
  change (∏ t : PortTriple m, portConnectorMatrix X (rowTargetMap π t) (colDecompMap π t)) = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  have h1 : (∏ i : Fin (m + 1),
      portConnectorMatrix X (rowTargetMap π (.inl i)) (colDecompMap π (.inl i))) =
      ∏ i : Fin (m + 1), X i (π i) := by
    apply Finset.prod_congr rfl
    intro i _
    simp [rowTargetMap, colDecompMap, portConnectorMatrix]
  have h2 : (∏ jk : Fin (m + 1) × Fin m,
      portConnectorMatrix X (rowTargetMap π (.inr (.inl jk)))
        (colDecompMap π (.inr (.inl jk)))) = 1 := by
    apply Finset.prod_eq_one
    rintro ⟨j, k⟩ _
    have hst := portHole_step (π.symm j) k
    simp [rowTargetMap, colDecompMap, portConnectorMatrix, hst]
  have h3 : (∏ ik : Fin (m + 1) × Fin m,
      portConnectorMatrix X (rowTargetMap π (.inr (.inr ik)))
        (colDecompMap π (.inr (.inr ik)))) = 1 := by
    apply Finset.prod_eq_one
    rintro ⟨i, k⟩ _
    have hst := portHole_step (π i) k
    simp [rowTargetMap, colDecompMap, portConnectorMatrix, hst]
  rw [h1, h2, h3, mul_one, mul_one]

private theorem exists_hole_of_inj_fin {m : ℕ} (f : Fin m → Fin (m + 1))
    (hinj : Function.Injective f) :
    ∃! h : Fin (m + 1), ∀ k : Fin m, f k ≠ h := by
  let img : Finset (Fin (m + 1)) := Finset.univ.image f
  have himg_card : img.card = m := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcomp_card : (Finset.univ \ img).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ img), Finset.card_fin, himg_card]
    omega
  obtain ⟨h, hh⟩ := Finset.card_eq_one.mp hcomp_card
  have hmem : ∀ x : Fin (m + 1), (∀ k : Fin m, f k ≠ x) ↔ x = h := by
    intro x
    have hx_iff : (∀ k : Fin m, f k ≠ x) ↔ x ∈ Finset.univ \ img := by
      simp [img]
    rw [hx_iff, hh, Finset.mem_singleton]
  refine ⟨h, (hmem h).mpr rfl, fun x hx => (hmem x).mp hx⟩

private theorem valid_perm_in_range_embedPortPerm {m : ℕ}
    (σ : Equiv.Perm (PortIdx (m + 1)))
    (hadj : ∀ c : PortIdx (m + 1), portGraphAdj (σ c) c) :
    ∃ π : Equiv.Perm (Fin (m + 1)), σ = embedPortPerm π := by
  have hrow_conn : ∀ (i : Fin (m + 1)) (k : Fin m),
      ∃ p : Fin (m + 1), σ (.inr (i, k)) = .inl (i, p) ∧
        (p.val = k.val ∨ p.val = k.val + 1) := by
    intro i k
    have hk := hadj (.inr (i, k))
    rcases hσ : σ (.inr (i, k)) with ⟨i', p⟩ | _
    · rw [hσ] at hk
      rcases hk with ⟨rfl, hstep⟩
      exact ⟨p, rfl, hstep⟩
    · rw [hσ] at hk
      exact False.elim hk
  let fRow (i : Fin (m + 1)) (k : Fin m) : Fin (m + 1) :=
    Classical.choose (hrow_conn i k)
  have hfRow_eq : ∀ i k, σ (.inr (i, k)) = .inl (i, fRow i k) :=
    fun i k => (Classical.choose_spec (hrow_conn i k)).1
  have hfRow_step : ∀ i k, (fRow i k).val = k.val ∨ (fRow i k).val = k.val + 1 :=
    fun i k => (Classical.choose_spec (hrow_conn i k)).2
  have hfRow_inj : ∀ i, Function.Injective (fRow i) := by
    intro i k₁ k₂ heq
    have hσeq : σ (.inr (i, k₁)) = σ (.inr (i, k₂)) := by
      rw [hfRow_eq, hfRow_eq, heq]
    exact (Prod.mk.inj (Sum.inr.inj (σ.injective hσeq))).2
  let πFun (i : Fin (m + 1)) : Fin (m + 1) :=
    Classical.choose (exists_hole_of_inj_fin (fRow i) (hfRow_inj i)).exists
  have hπFun_avoid : ∀ i k, fRow i k ≠ πFun i :=
    fun i => Classical.choose_spec (exists_hole_of_inj_fin (fRow i) (hfRow_inj i)).exists
  have hfRow_forced : ∀ i k, fRow i k = portHole (πFun i) k :=
    fun i k => portHole_forced (πFun i) (fRow i) (hfRow_step i) (hfRow_inj i) (hπFun_avoid i) k
  have hactive_match : ∀ i : Fin (m + 1), σ (.inl (πFun i, i)) = .inl (i, πFun i) := by
    intro i
    rcases hsym : σ.symm (.inl (i, πFun i)) with ⟨j', i'⟩ | ⟨i', k⟩
    · have hfwd : σ (.inl (j', i')) = .inl (i, πFun i) := by
        rw [← hsym, Equiv.apply_symm_apply]
      have hk := hadj (.inl (j', i'))
      rw [hfwd] at hk
      rcases hk with ⟨rfl, rfl⟩
      exact hfwd
    · have hfwd : σ (.inr (i', k)) = .inl (i, πFun i) := by
        rw [← hsym, Equiv.apply_symm_apply]
      rw [hfRow_eq i' k] at hfwd
      obtain ⟨rfl, hp⟩ := Prod.mk.inj (Sum.inl.inj hfwd)
      exact False.elim (hπFun_avoid i' k hp)
  have hcol_conn : ∀ (j : Fin (m + 1)) (k : Fin m),
      ∃ p : Fin (m + 1), σ.symm (.inr (j, k)) = .inl (j, p) ∧
        (p.val = k.val ∨ p.val = k.val + 1) := by
    intro j k
    have hk := hadj (σ.symm (.inr (j, k)))
    rw [Equiv.apply_symm_apply] at hk
    rcases hsym : σ.symm (.inr (j, k)) with ⟨j', p⟩ | _
    · rw [hsym] at hk
      rcases hk with ⟨rfl, hstep⟩
      exact ⟨p, rfl, hstep⟩
    · rw [hsym] at hk
      exact False.elim hk
  let fCol (j : Fin (m + 1)) (k : Fin m) : Fin (m + 1) :=
    Classical.choose (hcol_conn j k)
  have hfCol_eq : ∀ j k, σ (.inl (j, fCol j k)) = .inr (j, k) := by
    intro j k
    have hsym := (Classical.choose_spec (hcol_conn j k)).1
    rw [← hsym, Equiv.apply_symm_apply]
  have hfCol_step : ∀ j k, (fCol j k).val = k.val ∨ (fCol j k).val = k.val + 1 :=
    fun j k => (Classical.choose_spec (hcol_conn j k)).2
  have hfCol_inj : ∀ j, Function.Injective (fCol j) := by
    intro j k₁ k₂ heq
    have hσeq : σ (.inl (j, fCol j k₁)) = σ (.inl (j, fCol j k₂)) :=
      congrArg σ (congrArg (fun p => Sum.inl (j, p)) heq)
    rw [hfCol_eq j k₁, hfCol_eq j k₂] at hσeq
    exact (Prod.mk.inj (Sum.inr.inj hσeq)).2
  have hcol_avoid : ∀ i k, fCol (πFun i) k ≠ i := by
    intro i k heq
    have h1 := hfCol_eq (πFun i) k
    rw [heq, hactive_match i] at h1
    cases h1
  have hπFun_inj : Function.Injective πFun := by
    intro i₁ i₂ hπeq
    obtain ⟨h, _, huniq⟩ := exists_hole_of_inj_fin (fCol (πFun i₁)) (hfCol_inj (πFun i₁))
    have hi₁ : i₁ = h := huniq i₁ (hcol_avoid i₁)
    have hi₂ : i₂ = h := huniq i₂ (by simpa [hπeq] using hcol_avoid i₂)
    exact hi₁.trans hi₂.symm
  let π : Equiv.Perm (Fin (m + 1)) :=
    Equiv.ofBijective πFun ((Fintype.bijective_iff_injective_and_card πFun).mpr ⟨hπFun_inj, rfl⟩)
  have hπ_apply : ∀ i, π i = πFun i := fun _ => rfl
  have hfCol_forced : ∀ j k, fCol j k = portHole (π.symm j) k := by
    intro j k
    apply portHole_forced (π.symm j) (fCol j) (hfCol_step j) (hfCol_inj j) _ k
    intro k'
    have hav := hcol_avoid (π.symm j) k'
    have hπsym : πFun (π.symm j) = j := by
      rw [← hπ_apply]
      exact π.apply_symm_apply j
    rwa [hπsym] at hav
  refine ⟨π, ?_⟩
  ext c
  obtain ⟨t, rfl⟩ := (colDecompEquiv π).surjective c
  rw [embedPortPerm_colDecomp]
  rcases t with i | (⟨j, k⟩ | ⟨i, k⟩)
  · change σ (.inl (π i, i)) = .inl (i, π i)
    rw [hπ_apply]
    exact hactive_match i
  · change σ (.inl (j, portHole (π.symm j) k)) = .inr (j, k)
    rw [← hfCol_forced j k]
    exact hfCol_eq j k
  · change σ (.inr (i, k)) = .inl (i, portHole (π i) k)
    rw [hfRow_eq i k, hfRow_forced i k, hπ_apply]

/-- **Universal Degree-3 Port-Connector Permanent & Background-Pencil Identity
(`degree3_port_connector_permanent_exact`):**
Over every `CommSemiring R`, for every `n : ℕ`, every `n × n` matrix `X : Matrix (Fin n) (Fin n) R`,
and every `(2 n^2 - n) × (2 n^2 - n)` background matrix `B : Matrix (PortIdx n) (PortIdx n) R`
(such as an additive `u 1^T + 1 v^T` or prime background):
1. `(portConnectorMatrix X).permanent = X.permanent`, and
2. `[t^(2 n^2 - n)] per(B + t • portConnectorMatrix X) = X.permanent`. -/
theorem degree3_port_connector_permanent_exact {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (B : Matrix (PortIdx n) (PortIdx n) R) :
    (portConnectorMatrix X).permanent = X.permanent ∧
    ((Matrix.of fun u v : PortIdx n =>
      Polynomial.C (B u v) + Polynomial.C (portConnectorMatrix X u v) * Polynomial.X).permanent).coeff
      (2 * n ^ 2 - n) = X.permanent := by
  classical
  have hper : (portConnectorMatrix X).permanent = X.permanent := by
    rcases n with _ | m
    · haveI : IsEmpty (PortIdx 0) := by
        dsimp [PortIdx]
        infer_instance
      simp [Matrix.permanent]
    · unfold Matrix.permanent
      let validSet : Finset (Equiv.Perm (PortIdx (m + 1))) :=
        Finset.univ.image (embedPortPerm (m := m))
      have hsub :
          (∑ σ : Equiv.Perm (PortIdx (m + 1)),
            ∏ c : PortIdx (m + 1), portConnectorMatrix X (σ c) c) =
          ∑ σ ∈ validSet,
            ∏ c : PortIdx (m + 1), portConnectorMatrix X (σ c) c := by
        symm
        apply Finset.sum_subset (Finset.subset_univ validSet)
        intro σ _ hnot
        have hnot_adj : ¬ (∀ c : PortIdx (m + 1), portGraphAdj (σ c) c) := by
          intro hadj
          obtain ⟨π, rfl⟩ := valid_perm_in_range_embedPortPerm σ hadj
          exact hnot (Finset.mem_image.mpr ⟨π, Finset.mem_univ π, rfl⟩)
        obtain ⟨c, hc⟩ := Classical.not_forall.mp hnot_adj
        exact Finset.prod_eq_zero (Finset.mem_univ c)
          (portConnectorMatrix_eq_zero_of_not_adj X (σ c) c hc)
      rw [hsub]
      dsimp [validSet]
      rw [Finset.sum_image (fun _ _ _ _ h => embedPortPerm_injective h)]
      simp_rw [embedPortPerm_prod_weight]
      change X.transpose.permanent = X.permanent
      exact Matrix.permanent_transpose X
  refine ⟨hper, ?_⟩
  rw [← portIdx_card n, pencil_top_permanent_coeff B (portConnectorMatrix X), hper]

end Degree3PortConnectorPermanent

end PaperProofs.PermanentBoundaries

end
