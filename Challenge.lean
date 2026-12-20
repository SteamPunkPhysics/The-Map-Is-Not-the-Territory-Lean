module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Tactic
/-! # Challenge Statements: Specification Fidelity and Permanent Boundaries
Principal formal statements for (1) `NS1` printed strict-unary vs. `Fm.ofTree` divergences,
(2) finite-field regular-point, rank-descent (`𝔽_4/𝔽_2`), scalar gate-count, and Zariski boundaries,
and (3) infinite Cartesian-grid rational permanent forcing and degree-3 port-connector embeddings. -/
@[expose] public section
namespace PaperProofs.ClaudeRefutation
open scoped BigOperators
namespace NS1
inductive Tree where
  | nil
  | cons (a b : Tree)
deriving DecidableEq
namespace Tree
def hd : Tree → Tree | nil => nil | cons a _ => a
def tl : Tree → Tree | nil => nil | cons _ b => b
def size : Tree → ℕ | nil => 1 | cons a b => a.size + b.size + 1
def len : Tree → ℕ | nil => 0 | cons _ b => b.len + 1
def path : Tree → List Bool | nil => [] | cons a b => decide (a ≠ nil) :: b.path
def num : ℕ → Tree | 0 => nil | k + 1 => cons nil (num k)
def one : Tree := cons nil nil
theorem size_hd_le (x : Tree) : x.hd.size ≤ x.size :=
  Tree.casesOn x (Nat.le_refl _) fun a b => Nat.le_trans (Nat.le_add_right a.size b.size) (Nat.le_succ _)
theorem size_tl_le (x : Tree) : x.tl.size ≤ x.size :=
  Tree.casesOn x (Nat.le_refl _) fun a b => Nat.le_trans (Nat.le_add_left b.size a.size) (Nat.le_succ _)
end Tree
open _root_.PaperProofs.ClaudeRefutation.NS1.Tree
inductive Fm where
  | quote (c : Tree) | id | hd (a : Fm) | tl (a : Fm) | cons (a b : Fm)
  | ite (a b c : Fm) | run (a b : Fm) | guess | fail | theta (a : Fm) | mul (a : Fm)
deriving DecidableEq
namespace Fm
def code : Fm → Tree
  | quote c => .cons (num 0) c
  | id => .cons (num 1) .nil
  | hd a => .cons (num 2) a.code
  | tl a => .cons (num 3) a.code
  | cons a b => .cons (num 4) (.cons a.code b.code)
  | ite a b c => .cons (num 5) (.cons a.code (.cons b.code c.code))
  | run a b => .cons (num 6) (.cons a.code b.code)
  | guess => .cons (num 7) .nil
  | fail => .cons (num 8) .nil
  | theta a => .cons (num 9) a.code
  | mul a => .cons (num 10) a.code
def ofTree : Tree → Fm
  | .nil => quote .nil
  | .cons o a =>
    match o.len with
    | 0 => quote a | 1 => id | 2 => hd (ofTree a) | 3 => tl (ofTree a)
    | 4 => cons (ofTree a.hd) (ofTree a.tl)
    | 5 => ite (ofTree a.hd) (ofTree a.tl.hd) (ofTree a.tl.tl)
    | 6 => run (ofTree a.hd) (ofTree a.tl)
    | 7 => guess | 8 => fail | 9 => theta (ofTree a) | 10 => mul (ofTree a) | _ => fail
termination_by x => x.size
decreasing_by
  all_goals
    have h1 := size_hd_le a; have h2 := size_tl_le a
    have h3 := size_hd_le a.tl; have h4 := size_tl_le a.tl
    simp only [Tree.size]; omega
end Fm
structure Run (A : Type) where
  cost : ℕ
  th : A
  bill : List (List Bool)
  out : Tree
deriving DecidableEq
variable {A : Type} [CommRing A]
namespace Run
def seq (r s : Run A) : Run A := ⟨r.cost + s.cost, r.th * s.th, r.bill ++ s.bill, s.out⟩
def tick (r : Run A) (o : Tree) : Run A := ⟨r.cost + 1, r.th, r.bill, o⟩
def det (k : ℕ) (o : Tree) : Run A := ⟨k, 1, [], o⟩
end Run
inductive Ev (θ : List Bool → A) : Fm → Tree → List (Run A) → Prop
  | quote (c x : Tree) : Ev θ (.quote c) x [.det 1 c]
  | id (x : Tree) : Ev θ .id x [.det 1 x]
  | hd {a x l} : Ev θ a x l → Ev θ (.hd a) x (l.map fun r => r.tick r.out.hd)
  | tl {a x l} : Ev θ a x l → Ev θ (.tl a) x (l.map fun r => r.tick r.out.tl)
  | cons {a b x la lb} : Ev θ a x la → Ev θ b x lb →
      Ev θ (.cons a b) x (la.flatMap fun r => lb.map fun s => (r.seq s).tick (.cons r.out s.out))
  | ite {a b c x la} {L : Run A → List (Run A)} : Ev θ a x la →
      (∀ r ∈ la, r.out ≠ .nil → Ev θ b x (L r)) → (∀ r ∈ la, r.out = .nil → Ev θ c x (L r)) →
      Ev θ (.ite a b c) x (la.flatMap fun r => (L r).map fun s => (r.seq s).tick s.out)
  | run {a b x la lb} {L : Run A → Run A → List (Run A)} : Ev θ a x la → Ev θ b x lb →
      (∀ r ∈ la, ∀ s ∈ lb, Ev θ (Fm.ofTree r.out) s.out (L r s)) →
      Ev θ (.run a b) x (la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out)
  | guess (x : Tree) : Ev θ .guess x [.det 1 .nil, .det 1 Tree.one]
  | fail (x : Tree) : Ev θ .fail x []
  | theta {a x l} : Ev θ a x l → Ev θ (.theta a) x (l.map fun r => ⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩)
  | mul {a x l} : Ev θ a x l → Ev θ (.mul a) x (l.map fun r => ⟨r.cost + 1, r.th, r.bill ++ [r.out.path], .nil⟩)
end NS1
open NS1 NS1.Tree
def unary? : Tree → Option ℕ
  | .nil => some 0
  | .cons .nil tail => (unary? tail).map Nat.succ
  | .cons (.cons _ _) _ => none
def strictOfTree : Tree → Fm
  | .nil => .quote .nil
  | .cons o a =>
    match unary? o with
    | some 0 => .quote a | some 1 => .id | some 2 => .hd (strictOfTree a) | some 3 => .tl (strictOfTree a)
    | some 4 => .cons (strictOfTree a.hd) (strictOfTree a.tl)
    | some 5 => .ite (strictOfTree a.hd) (strictOfTree a.tl.hd) (strictOfTree a.tl.tl)
    | some 6 => .run (strictOfTree a.hd) (strictOfTree a.tl)
    | some 7 => .guess | some 8 => .fail | some 9 => .theta (strictOfTree a)
    | some 10 => .mul (strictOfTree a) | _ => .fail
termination_by x => x.size
decreasing_by
  all_goals
    have h1 := size_hd_le a; have h2 := size_tl_le a
    have h3 := size_hd_le a.tl; have h4 := size_tl_le a.tl
    simp only [Tree.size]; omega
inductive StrictEv {A : Type} [CommRing A] (θ : List Bool → A) : Fm → Tree → List (Run A) → Prop
  | quote (c x : Tree) : StrictEv θ (.quote c) x [.det 1 c]
  | id (x : Tree) : StrictEv θ .id x [.det 1 x]
  | hd {a x l} : StrictEv θ a x l → StrictEv θ (.hd a) x (l.map fun r => r.tick r.out.hd)
  | tl {a x l} : StrictEv θ a x l → StrictEv θ (.tl a) x (l.map fun r => r.tick r.out.tl)
  | cons {a b x la lb} : StrictEv θ a x la → StrictEv θ b x lb →
      StrictEv θ (.cons a b) x (la.flatMap fun r => lb.map fun s => (r.seq s).tick (.cons r.out s.out))
  | ite {a b c x la} {L : Run A → List (Run A)} : StrictEv θ a x la →
      (∀ r ∈ la, r.out ≠ .nil → StrictEv θ b x (L r)) → (∀ r ∈ la, r.out = .nil → StrictEv θ c x (L r)) →
      StrictEv θ (.ite a b c) x (la.flatMap fun r => (L r).map fun s => (r.seq s).tick s.out)
  | run {a b x la lb} {L : Run A → Run A → List (Run A)} : StrictEv θ a x la → StrictEv θ b x lb →
      (∀ r ∈ la, ∀ s ∈ lb, StrictEv θ (strictOfTree r.out) s.out (L r s)) →
      StrictEv θ (.run a b) x (la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out)
  | guess (x : Tree) : StrictEv θ .guess x [.det 1 .nil, .det 1 Tree.one]
  | fail (x : Tree) : StrictEv θ .fail x []
  | theta {a x l} : StrictEv θ a x l → StrictEv θ (.theta a) x (l.map fun r => ⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩)
  | mul {a x l} : StrictEv θ a x l → StrictEv θ (.mul a) x (l.map fun r => ⟨r.cost + 1, r.th, r.bill ++ [r.out.path], .nil⟩)
def weightSum {A : Type} [CommRing A] (runs : List (Run A)) : A := (runs.map Run.th).sum
def payload (k : ℕ) : Tree := .cons (.cons one (num k)) .nil
def outer : Fm := .run .id (.quote .nil)
def selfCall : Fm := .run .id .id
def selfData : Tree := .cons (.cons one (num 5)) (.cons Fm.id.code Fm.id.code)
def outerFixed29 : Fm := .run (.quote (payload 0)) (.quote .nil)
theorem claude_31node_value_split (θ : List Bool → ℤ) :
    (Tree.cons outer.code (payload 0)).size = 31 ∧ Fm.ofTree outer.code = outer ∧
    strictOfTree outer.code = outer ∧
    (∃ l_ev l_st : List (Run ℤ), Ev θ outer (payload 0) l_ev ∧ StrictEv θ outer (payload 0) l_st ∧
      (∀ r ∈ l_ev, r.cost = 4) ∧ weightSum l_ev = 1 ∧ weightSum l_st = 0 ∧ weightSum l_ev ≠ weightSum l_st) := by sorry
theorem claude_halting_promise_split {A : Type} [CommRing A] (θ : List Bool → A) :
    (Tree.cons selfCall.code selfData).size = 53 ∧ Fm.ofTree selfCall.code = selfCall ∧
    strictOfTree selfCall.code = selfCall ∧ StrictEv θ selfCall selfData [] ∧
    ¬ ∃ l, Ev θ selfCall selfData l := by sorry
theorem claude_29node_input_independent_split :
    (Tree.cons outerFixed29.code .nil).size = 29 ∧ Fm.ofTree outerFixed29.code = outerFixed29 ∧
    strictOfTree outerFixed29.code = outerFixed29 ∧
    ∀ (θ : List Bool → ℤ) (x y : Tree), ∃ l_ev l_st : List (Run ℤ),
      Ev θ outerFixed29 y l_ev ∧ StrictEv θ outerFixed29 x l_st ∧
      (∀ r ∈ l_ev, r.cost = 4) ∧ weightSum l_ev = 1 ∧ weightSum l_st = 0 := by sorry
end PaperProofs.ClaudeRefutation
namespace PaperProofs.OpenAIRefutation
open scoped BigOperators
abbrev MatrixPairVar (s : ℕ) := (Fin s × Fin s) ⊕ (Fin s × Fin s)
noncomputable def matMulEntryPoly {F : Type*} [CommSemiring F] (s : ℕ) (i j : Fin s) :
    MvPolynomial (MatrixPairVar s) F :=
  ∑ k : Fin s, MvPolynomial.X (Sum.inl (i, k)) * MvPolynomial.X (Sum.inr (k, j))
theorem lemma24_no_regular_point_over_finiteField (F : Type*) [Field F] [Fintype F] {s : ℕ} (hs : 0 < s) :
    ∃ D : MvPolynomial (MatrixPairVar s) F, D ≠ 0 ∧ ¬ ∃ a : MatrixPairVar s → F, MvPolynomial.eval a D ≠ 0 := by sorry
def f4MulBilin (R : Type*) [CommRing R] (x y : Fin 2 → R) : Fin 2 → R :=
  ![x 0 * y 0 + x 1 * y 1, x 0 * y 1 + x 1 * y 0 + x 1 * y 1]
def HasBilinearRankLE (R : Type*) [CommRing R] (r : ℕ) (B : (Fin 2 → R) → (Fin 2 → R) → (Fin 2 → R)) : Prop :=
  ∃ (u v w : Fin r → Fin 2 → R), ∀ (x y : Fin 2 → R) (k : Fin 2),
    B x y k = ∑ t : Fin r, (u t 0 * x 0 + u t 1 * x 1) * (v t 0 * y 0 + v t 1 * y 1) * w t k
theorem f4MulTensor_rank3_over_f2 : HasBilinearRankLE (ZMod 2) 3 (f4MulBilin (ZMod 2)) := by sorry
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
@[simp] private theorem f4_mul_im (a b : F4) : (a * b).im = a.re * b.im + a.im * b.re + a.im * b.im := rfl
instance : CommRing F4 where
  zero := 0; one := 1; add := (· + ·); neg := Neg.neg; sub := (· - ·); mul := (· * ·)
  nsmul := nsmulRec; zsmul := zsmulRec; npow := npowRec
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero _ := rfl; nsmul_succ _ _ := rfl; zsmul_zero' _ := rfl; zsmul_succ' _ _ := rfl; zsmul_neg' _ _ := rfl
  npow_zero _ := rfl; npow_succ _ _ := rfl; one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  mul_comm a b := by ext <;> simp <;> ring
theorem extension_rank_bound_does_not_transfer_to_groundField :
    IsField F4 ∧ HasBilinearRankLE F4 2 (f4MulBilin F4) ∧ ¬ HasBilinearRankLE (ZMod 2) 2 (f4MulBilin (ZMod 2)) := by sorry
inductive DivStep (F I : Type*) where
  | const (c : F) | input (v : I) | add (u v : ℕ) | sub (u v : ℕ) | mul (u v : ℕ) | quot (u v : ℕ)
def isConstStep {F I : Type*} : DivStep F I → Bool | .const _ => true | _ => false
def isConstWire {F I : Type*} (P : List (DivStep F I)) (idx : ℕ) : Bool :=
  match P[idx]? with | some s => isConstStep s | none => false
def stepPrintedNonscalar {F I : Type*} (isConst : ℕ → Bool) : DivStep F I → ℕ
  | .mul u v => if !isConst u && !isConst v then 1 else 0 | .quot _ v => if !isConst v then 1 else 0 | _ => 0
def printedNonscalarCount {F I : Type*} (P : List (DivStep F I)) : ℕ := (P.map (stepPrintedNonscalar (isConstWire P))).sum
def stepLeanProdQuot {F I : Type*} : DivStep F I → ℕ | .mul _ _ => 1 | .quot _ _ => 1 | _ => 0
def leanProductQuotientCount {F I : Type*} (P : List (DivStep F I)) : ℕ := (P.map stepLeanProdQuot).sum
def repeatMulZero {F I : Type*} : ℕ → ℕ → List (DivStep F I)
  | 0, _ => [] | k + 1, cur => .mul 0 cur :: repeatMulZero k (cur + 1)
def scalarMulChain {F I : Type*} (c : F) (v : I) (m : ℕ) : List (DivStep F I) := .const c :: .input v :: repeatMulZero m 1
noncomputable def evalDivStepPoly {F I : Type*} [Field F]
    (P : List (DivStep F I)) (env : List (MvPolynomial I F)) : DivStep F I → MvPolynomial I F
  | .const c => MvPolynomial.C c | .input v => MvPolynomial.X v
  | .add u v => env.getD u 0 + env.getD v 0 | .sub u v => env.getD u 0 - env.getD v 0 | .mul u v => env.getD u 0 * env.getD v 0
  | .quot u v => Option.casesOn P[v]? 0 fun st => DivStep.casesOn st (fun c => env.getD u 0 * MvPolynomial.C (c⁻¹))
      (fun _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
noncomputable def runDivStepsPoly {F I : Type*} [Field F]
    (P : List (DivStep F I)) (env : List (MvPolynomial I F)) : List (DivStep F I) → List (MvPolynomial I F)
  | [] => env | s :: ss => runDivStepsPoly P (env ++ [evalDivStepPoly P env s]) ss
noncomputable def evalDivProgPoly {F I : Type*} [Field F] (P : List (DivStep F I)) : MvPolynomial I F :=
  (runDivStepsPoly P [] P).getLastD 0
def IsValidDivFreeStepAt {F I : Type*} (idx : ℕ) (s : DivStep F I) : Prop :=
  DivStep.casesOn s (fun _ => True) (fun _ => True) (fun u w => u < idx ∧ w < idx)
    (fun u w => u < idx ∧ w < idx) (fun u w => u < idx ∧ w < idx) (fun _ _ => False)
def IsValidDivFreeSteps {F I : Type*} : ℕ → List (DivStep F I) → Prop
  | _, [] => True | idx, s :: rest => IsValidDivFreeStepAt idx s ∧ IsValidDivFreeSteps (idx + 1) rest
def IsValidDivFreeSLP {F I : Type*} (P : List (DivStep F I)) : Prop := P ≠ [] ∧ IsValidDivFreeSteps 0 P
theorem unbounded_gap_printedNonscalar_vs_leanProductQuotientCount {F I : Type*} [Field F] (v : I) (m : ℕ) :
    IsValidDivFreeSLP (scalarMulChain (1 : F) v m) ∧ evalDivProgPoly (scalarMulChain (1 : F) v m) = MvPolynomial.X v ∧
    printedNonscalarCount (scalarMulChain (1 : F) v m) = 0 ∧ leanProductQuotientCount (scalarMulChain (1 : F) v m) = m ∧
    ∃ P : List (DivStep F I), IsValidDivFreeSLP P ∧ evalDivProgPoly P = MvPolynomial.X v ∧
      printedNonscalarCount P = 0 ∧ leanProductQuotientCount P = m := by sorry
def zariskiClosureOver (F I : Type*) [CommSemiring F] (S : Set (I → F)) : Set (I → F) :=
  {x | ∀ p : MvPolynomial I F, (∀ y ∈ S, MvPolynomial.eval y p = 0) → MvPolynomial.eval x p = 0}
def GroundFieldBorderRankAtMost {F I : Type*} [CommSemiring F] (RankAtMost : (I → F) → Prop) (T : I → F) : Prop :=
  T ∈ zariskiClosureOver F I {S | RankAtMost S}
theorem finiteField_groundField_borderRank_collapses_to_rank {F I : Type*} [Field F] [Fintype F] [Fintype I]
    (RankAtMost : (I → F) → Prop) (T : I → F) : GroundFieldBorderRankAtMost RankAtMost T ↔ RankAtMost T := by sorry
def FormalCorrectMatrixPoly {F : Type*} [CommSemiring F] (s : ℕ) (P : Fin s → Fin s → MvPolynomial (MatrixPairVar s) F) : Prop := ∀ i j : Fin s, P i j = matMulEntryPoly s i j
def PointwiseCorrectMatrixPoly {F : Type*} [CommSemiring F] (s : ℕ) (P : Fin s → Fin s → MvPolynomial (MatrixPairVar s) F) : Prop :=
  ∀ (a : MatrixPairVar s → F) (i j : Fin s), MvPolynomial.eval a (P i j) = ∑ k : Fin s, a (Sum.inl (i, k)) * a (Sum.inr (k, j))
theorem pointwise_matrixMul_without_formalCorrect_over_finiteField (F : Type*) [Field F] [Fintype F] {s : ℕ} (hs : 0 < s) :
    ∃ P : Fin s → Fin s → MvPolynomial (MatrixPairVar s) F, PointwiseCorrectMatrixPoly s P ∧ ¬ FormalCorrectMatrixPoly s P := by sorry
end PaperProofs.OpenAIRefutation
namespace PaperProofs.PermanentBoundaries
open scoped BigOperators Polynomial
noncomputable def indetMatrix (n : ℕ) (R : Type*) [CommSemiring R] : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n * n)) R) := Matrix.of fun i j => MvPolynomial.X (finProdFinEquiv (i, j))
theorem finite_branch_rational_cartesian_grid_forces_permanent {R : Type*} [CommRing R] [IsDomain R]
    {n B : ℕ} (S : Fin (n * n) → Set R) (hS : ∀ k : Fin (n * n), (S k).Infinite) (p q : Fin B → MvPolynomial (Fin (n * n)) R)
    (hcover : ∀ x : Fin (n * n) → R, (∀ k : Fin (n * n), x k ∈ S k) → ∃ b : Fin B, MvPolynomial.eval x (q b) ≠ 0 ∧
      MvPolynomial.eval x (p b) = MvPolynomial.eval x (q b) * (Matrix.of fun i j : Fin n => x (finProdFinEquiv (i, j))).permanent) :
    ∃ b : Fin B, q b ≠ 0 ∧ p b = q b * (indetMatrix n R).permanent := by sorry
abbrev PortIdx (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin (n - 1))
def portConnectorMatrix {R : Type*} [CommSemiring R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R) : Matrix (PortIdx n) (PortIdx n) R
  | .inl (i, j), .inl (j', i') => if j' = j ∧ i' = i then X i j else 0
  | .inl (i, j), .inr (i', k) => if i' = i ∧ (j.val = k.val ∨ j.val = k.val + 1) then 1 else 0
  | .inr (j, k), .inl (j', i') => if j' = j ∧ (i'.val = k.val ∨ i'.val = k.val + 1) then 1 else 0
  | .inr _, .inr _ => 0
open Classical in
theorem portConnectorMatrix_order_and_degree_le_three {R : Type*} [CommSemiring R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R) :
    Fintype.card (PortIdx n) = 2 * n ^ 2 - n ∧
    (∀ u : PortIdx n, (Finset.univ.filter (fun v : PortIdx n => portConnectorMatrix X u v ≠ 0)).card ≤ 3) ∧
    (∀ v : PortIdx n, (Finset.univ.filter (fun u : PortIdx n => portConnectorMatrix X u v ≠ 0)).card ≤ 3) := by sorry
theorem degree3_port_connector_permanent_exact {R : Type*} [CommSemiring R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) (B : Matrix (PortIdx n) (PortIdx n) R) :
    (portConnectorMatrix X).permanent = X.permanent ∧
    ((Matrix.of fun u v : PortIdx n => Polynomial.C (B u v) + Polynomial.C (portConnectorMatrix X u v) * Polynomial.X).permanent).coeff
      (2 * n ^ 2 - n) = X.permanent := by sorry
end PaperProofs.PermanentBoundaries
end
