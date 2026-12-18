module

/-
Core NS1 machine declarations excerpted from Anthropic, PBC, copyright 2026, Apache-2.0.
Source: anthropics/formal-math commit 11b6c7e3c927df2658f513b6b68ea7f8929c62c5, vp-vnp/NS1/Machine.lean.
Unneeded declarations and comments omitted; layout adapted for standalone verification.
All theorems and counterexample constructions in `PaperProofs.ClaudeRefutation` are original
formal verification artifacts for the companion manuscript.
-/
public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Tactic

@[expose] public section

namespace PaperProofs.ClaudeRefutation

open scoped BigOperators

/-! ## Part 1: Excerpted NS1 Machine Semantics (Apache-2.0, `anthropics/formal-math` `11b6c7e`) -/

namespace NS1

inductive Tree where
  | nil
  | cons (a b : Tree)
deriving DecidableEq

namespace Tree

def hd : Tree → Tree
  | nil => nil
  | cons a _ => a

def tl : Tree → Tree
  | nil => nil
  | cons _ b => b

def size : Tree → ℕ
  | nil => 1
  | cons a b => a.size + b.size + 1

def len : Tree → ℕ
  | nil => 0
  | cons _ b => b.len + 1

def path : Tree → List Bool
  | nil => []
  | cons a b => decide (a ≠ nil) :: b.path

def num : ℕ → Tree
  | 0 => nil
  | k + 1 => cons nil (num k)

def one : Tree := cons nil nil

@[simp] theorem len_num (k : ℕ) : (num k).len = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [num, len, ih]

theorem size_pos (x : Tree) : 0 < x.size := by
  cases x <;> simp [size]

theorem size_hd_le (x : Tree) : x.hd.size ≤ x.size :=
  Tree.casesOn x (Nat.le_refl _) fun a b => Nat.le_trans (Nat.le_add_right a.size b.size) (Nat.le_succ _)

theorem size_tl_le (x : Tree) : x.tl.size ≤ x.size :=
  Tree.casesOn x (Nat.le_refl _) fun a b => Nat.le_trans (Nat.le_add_left b.size a.size) (Nat.le_succ _)

end Tree

open _root_.PaperProofs.ClaudeRefutation.NS1.Tree

inductive Fm where
  | quote (c : Tree)
  | id
  | hd (a : Fm)
  | tl (a : Fm)
  | cons (a b : Fm)
  | ite (a b c : Fm)
  | run (a b : Fm)
  | guess
  | fail
  | theta (a : Fm)
  | mul (a : Fm)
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
    | 0 => quote a
    | 1 => id
    | 2 => hd (ofTree a)
    | 3 => tl (ofTree a)
    | 4 => cons (ofTree a.hd) (ofTree a.tl)
    | 5 => ite (ofTree a.hd) (ofTree a.tl.hd) (ofTree a.tl.tl)
    | 6 => run (ofTree a.hd) (ofTree a.tl)
    | 7 => guess
    | 8 => fail
    | 9 => theta (ofTree a)
    | 10 => mul (ofTree a)
    | _ => fail
termination_by x => x.size
decreasing_by
  all_goals
    have h1 := size_hd_le a
    have h2 := size_tl_le a
    have h3 := size_hd_le a.tl
    have h4 := size_tl_le a.tl
    simp only [Tree.size]
    omega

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
  | hd {a : Fm} {x : Tree} {l : List (Run A)} :
      Ev θ a x l → Ev θ (.hd a) x (l.map fun r => r.tick r.out.hd)
  | tl {a : Fm} {x : Tree} {l : List (Run A)} :
      Ev θ a x l → Ev θ (.tl a) x (l.map fun r => r.tick r.out.tl)
  | cons {a b : Fm} {x : Tree} {la lb : List (Run A)} :
      Ev θ a x la → Ev θ b x lb →
      Ev θ (.cons a b) x (la.flatMap fun r => lb.map fun s => (r.seq s).tick (.cons r.out s.out))
  | ite {a b c : Fm} {x : Tree} {la : List (Run A)} {L : Run A → List (Run A)} :
      Ev θ a x la →
      (∀ r ∈ la, r.out ≠ .nil → Ev θ b x (L r)) →
      (∀ r ∈ la, r.out = .nil → Ev θ c x (L r)) →
      Ev θ (.ite a b c) x (la.flatMap fun r => (L r).map fun s => (r.seq s).tick s.out)
  | run {a b : Fm} {x : Tree} {la lb : List (Run A)} {L : Run A → Run A → List (Run A)} :
      Ev θ a x la → Ev θ b x lb →
      (∀ r ∈ la, ∀ s ∈ lb, Ev θ (Fm.ofTree r.out) s.out (L r s)) →
      Ev θ (.run a b) x
        (la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out)
  | guess (x : Tree) : Ev θ .guess x [.det 1 .nil, .det 1 Tree.one]
  | fail (x : Tree) : Ev θ .fail x []
  | theta {a : Fm} {x : Tree} {l : List (Run A)} :
      Ev θ a x l →
      Ev θ (.theta a) x (l.map fun r => ⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩)
  | mul {a : Fm} {x : Tree} {l : List (Run A)} :
      Ev θ a x l →
      Ev θ (.mul a) x (l.map fun r => ⟨r.cost + 1, r.th, r.bill ++ [r.out.path], .nil⟩)

end NS1

open NS1 NS1.Tree

/-! ## Part 2: Printed Strict-Unary Semantics vs. Released `Fm.ofTree` Semantics -/

/-- Strict unary tag reader from Section I.1: accepts `num k` iff every spine head is `nil`. -/
def unary? : Tree → Option ℕ
  | .nil => some 0
  | .cons .nil tail => (unary? tail).map Nat.succ
  | .cons (.cons _ _) _ => none

/-- Strict formula decoder matching the printed canonical unary tag specification at every node. -/
def strictOfTree : Tree → Fm
  | .nil => .quote .nil
  | .cons o a =>
    match unary? o with
    | some 0 => .quote a
    | some 1 => .id
    | some 2 => .hd (strictOfTree a)
    | some 3 => .tl (strictOfTree a)
    | some 4 => .cons (strictOfTree a.hd) (strictOfTree a.tl)
    | some 5 => .ite (strictOfTree a.hd) (strictOfTree a.tl.hd) (strictOfTree a.tl.tl)
    | some 6 => .run (strictOfTree a.hd) (strictOfTree a.tl)
    | some 7 => .guess
    | some 8 => .fail
    | some 9 => .theta (strictOfTree a)
    | some 10 => .mul (strictOfTree a)
    | _ => .fail
termination_by x => x.size
decreasing_by
  all_goals
    have h1 := size_hd_le a
    have h2 := size_tl_le a
    have h3 := size_hd_le a.tl
    have h4 := size_tl_le a.tl
    simp only [Tree.size]
    omega

/-- All-runs operational semantics with dynamic `.run` decoding performed by `strictOfTree`. -/
inductive StrictEv {A : Type} [CommRing A] (θ : List Bool → A) : Fm → Tree → List (Run A) → Prop
  | quote (c x : Tree) : StrictEv θ (.quote c) x [.det 1 c]
  | id (x : Tree) : StrictEv θ .id x [.det 1 x]
  | hd {a : Fm} {x : Tree} {l : List (Run A)} :
      StrictEv θ a x l → StrictEv θ (.hd a) x (l.map fun r => r.tick r.out.hd)
  | tl {a : Fm} {x : Tree} {l : List (Run A)} :
      StrictEv θ a x l → StrictEv θ (.tl a) x (l.map fun r => r.tick r.out.tl)
  | cons {a b : Fm} {x : Tree} {la lb : List (Run A)} :
      StrictEv θ a x la → StrictEv θ b x lb →
      StrictEv θ (.cons a b) x
        (la.flatMap fun r => lb.map fun s => (r.seq s).tick (.cons r.out s.out))
  | ite {a b c : Fm} {x : Tree} {la : List (Run A)} {L : Run A → List (Run A)} :
      StrictEv θ a x la →
      (∀ r ∈ la, r.out ≠ .nil → StrictEv θ b x (L r)) →
      (∀ r ∈ la, r.out = .nil → StrictEv θ c x (L r)) →
      StrictEv θ (.ite a b c) x (la.flatMap fun r => (L r).map fun s => (r.seq s).tick s.out)
  | run {a b : Fm} {x : Tree} {la lb : List (Run A)} {L : Run A → Run A → List (Run A)} :
      StrictEv θ a x la → StrictEv θ b x lb →
      (∀ r ∈ la, ∀ s ∈ lb, StrictEv θ (strictOfTree r.out) s.out (L r s)) →
      StrictEv θ (.run a b) x
        (la.flatMap fun r => lb.flatMap fun s => (L r s).map fun t => ((r.seq s).seq t).tick t.out)
  | guess (x : Tree) : StrictEv θ .guess x [.det 1 .nil, .det 1 Tree.one]
  | fail (x : Tree) : StrictEv θ .fail x []
  | theta {a : Fm} {x : Tree} {l : List (Run A)} :
      StrictEv θ a x l →
      StrictEv θ (.theta a) x (l.map fun r => ⟨r.cost + 1, r.th * θ r.out.path, r.bill, .nil⟩)
  | mul {a : Fm} {x : Tree} {l : List (Run A)} :
      StrictEv θ a x l →
      StrictEv θ (.mul a) x (l.map fun r => ⟨r.cost + 1, r.th, r.bill ++ [r.out.path], .nil⟩)

/-- Sum of run weights across an all-runs derivation list. -/
def weightSum {A : Type} [CommRing A] (runs : List (Run A)) : A :=
  (runs.map Run.th).sum

/-- Malformed-tag data tree whose tag spine has right-length `k + 1` and non-nil first head `one`. -/
def payload (k : ℕ) : Tree := .cons (.cons one (num k)) .nil

/-- Canonical outer program `run(id, quote(nil))` invoking the input tree on `nil`. -/
def outer : Fm := .run .id (.quote .nil)

theorem strict_rejects_tag (k : ℕ) : unary? (payload k).hd = none := rfl

theorem strict_rejects_payload (k : ℕ) : strictOfTree (payload k) = .fail := by
  simp [strictOfTree, payload, unary?, Tree.one]

theorem upstream_tags : Fm.ofTree (payload 0) = .id ∧ Fm.ofTree (payload 6) = .guess := by
  simp [Fm.ofTree, payload, Tree.len, Tree.num]

theorem outer_canonical_both_decoders :
    Fm.ofTree outer.code = outer ∧ strictOfTree outer.code = outer := by
  constructor <;> simp [Fm.ofTree, strictOfTree, unary?, outer, Fm.code,
    Tree.len, Tree.num, Tree.hd, Tree.tl]

theorem ev_outer_payload0 {A : Type} [CommRing A] (θ : List Bool → A) :
    Ev θ outer (payload 0) [Run.det 4 .nil] := by
  have h := Ev.run (θ := θ) (L := fun _ _ => [Run.det 1 .nil])
    (Ev.id (payload 0)) (Ev.quote .nil (payload 0)) (by
      intro r hr s hs
      simp only [List.mem_singleton] at hr hs
      subst r; subst s
      change Ev θ (Fm.ofTree (payload 0)) .nil [Run.det 1 .nil]
      rw [upstream_tags.1]
      exact Ev.id _)
  simpa [outer, Run.seq, Run.tick, Run.det] using h

theorem strictEv_outer_payload (k : ℕ) {A : Type} [CommRing A] (θ : List Bool → A) :
    StrictEv θ outer (payload k) [] := by
  exact StrictEv.run (θ := θ) (L := fun _ _ => [])
    (StrictEv.id (payload k)) (StrictEv.quote .nil (payload k)) (by
      intro r hr s hs
      simp only [List.mem_singleton] at hr hs
      subst r; subst s
      change StrictEv θ (strictOfTree (payload k)) .nil []
      rw [strict_rejects_payload k]
      exact StrictEv.fail _)

/-- **Counterexample 1 (31-Node Deterministic Value Split):**
On the canonical program `outer = .run .id (.quote .nil)` and argument `payload 0`
(combined pair tree size `31`), released `Ev` halts in cost `4` with weight sum `1`,
whereas strict Section-I.1 `StrictEv` yields `0` accepting runs and weight sum `0` (`1 ≠ 0`). -/
theorem claude_31node_value_split (θ : List Bool → ℤ) :
    (Tree.cons outer.code (payload 0)).size = 31 ∧
    Fm.ofTree outer.code = outer ∧
    strictOfTree outer.code = outer ∧
    (∃ l_ev l_st : List (Run ℤ),
      Ev θ outer (payload 0) l_ev ∧
      StrictEv θ outer (payload 0) l_st ∧
      (∀ r ∈ l_ev, r.cost = 4) ∧
      weightSum l_ev = 1 ∧
      weightSum l_st = 0 ∧
      weightSum l_ev ≠ weightSum l_st) := by
  refine ⟨by decide, outer_canonical_both_decoders.1, outer_canonical_both_decoders.2, ?_⟩
  refine ⟨[Run.det 4 .nil], [], ev_outer_payload0 θ, strictEv_outer_payload 0 θ, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r; rfl
  · simp [weightSum, Run.det]
  · simp [weightSum]
  · simp [weightSum, Run.det]

/-! ## Part 3: Iterated Nondeterministic `2^r` vs `0` Accepting-Runs Split -/

theorem ev_outer_payload6 {A : Type} [CommRing A] (θ : List Bool → A) :
    Ev θ outer (payload 6) [Run.det 4 .nil, Run.det 4 one] := by
  have h := Ev.run (θ := θ) (L := fun _ _ => [Run.det 1 .nil, Run.det 1 one])
    (Ev.id (payload 6)) (Ev.quote .nil (payload 6)) (by
      intro r hr s hs
      simp only [List.mem_singleton] at hr hs
      subst r; subst s
      change Ev θ (Fm.ofTree (payload 6)) .nil [Run.det 1 .nil, Run.det 1 one]
      rw [upstream_tags.2]
      exact Ev.guess _)
  simpa [outer, Run.seq, Run.tick, Run.det] using h

/-- `r`-fold paired execution of `outer`: `iterOuter 0 = outer`, `iterOuter (k+1) = .cons outer (iterOuter k)`
so `iterOuter k` executes `k + 1` dynamic copies of `outer` on the input. -/
def iterOuter : ℕ → Fm
  | 0 => outer
  | k + 1 => .cons outer (iterOuter k)

private theorem flatMap_length_const {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (h : ∀ x ∈ l, (f x).length = m) :
    (l.flatMap f).length = l.length * m := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]
    ring

private theorem weightSum_eq_length_of_unit (l : List (Run ℤ)) (h : ∀ r ∈ l, r.th = 1) :
    weightSum l = (l.length : ℤ) := by
  induction l with
  | nil => simp [weightSum]
  | cons r tl ih =>
    have hr : r.th = 1 := h r (by simp)
    have htl : weightSum tl = (tl.length : ℤ) := ih (fun x hx => h x (by simp [hx]))
    simp only [weightSum, List.map_cons, List.sum_cons, List.length_cons] at htl ⊢
    rw [hr, htl]
    push_cast
    ring

theorem ev_iterOuter_payload6 (k : ℕ) (θ : List Bool → ℤ) :
    ∃ l : List (Run ℤ),
      Ev θ (iterOuter k) (payload 6) l ∧
      l.length = 2 ^ (k + 1) ∧
      (∀ r ∈ l, r.th = 1) := by
  induction k with
  | zero =>
    refine ⟨[Run.det 4 .nil, Run.det 4 one], ev_outer_payload6 θ, by simp, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  | succ k ih =>
    obtain ⟨lb, hlb, hlen, hth⟩ := ih
    let la : List (Run ℤ) := [Run.det 4 .nil, Run.det 4 one]
    let l_next := la.flatMap fun r => lb.map fun s => (r.seq s).tick (.cons r.out s.out)
    refine ⟨l_next, Ev.cons (ev_outer_payload6 θ) hlb, ?_, ?_⟩
    · have hflat : l_next.length = la.length * lb.length := by
        apply flatMap_length_const
        intro r _
        simp
      rw [hflat]
      change 2 * lb.length = 2 ^ (k + 1 + 1)
      rw [hlen]
      ring
    · intro u hu
      simp only [l_next, List.mem_flatMap, List.mem_map] at hu
      obtain ⟨r, hr, s, hs, rfl⟩ := hu
      have hr1 : r.th = 1 := by
        simp only [la, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> rfl
      have hs1 : s.th = 1 := hth s hs
      simp [Run.tick, Run.seq, hr1, hs1]

theorem strictEv_iterOuter_payload6 (k : ℕ) (θ : List Bool → ℤ) :
    StrictEv θ (iterOuter k) (payload 6) [] := by
  induction k with
  | zero => exact strictEv_outer_payload 6 θ
  | succ k ih =>
    have h := StrictEv.cons (strictEv_outer_payload 6 θ) ih
    simpa [iterOuter] using h

/-- **Counterexample 2 (`2^r` vs `0` Nondeterministic Accepting-Runs Split):**
For every `k : ℕ` (denoting `r = k + 1 ≥ 1` paired executions of `outer` on `payload 6`),
`StrictEv` yields `0` accepting runs (`weightSum = 0`) while `Ev` yields `2^(k+1)` accepting runs
with `weightSum = 2^(k+1) ≠ 0`. -/
theorem claude_nondet_r_guesses_split (k : ℕ) (θ : List Bool → ℤ) :
    ∃ l_ev l_st : List (Run ℤ),
      Ev θ (iterOuter k) (payload 6) l_ev ∧
      StrictEv θ (iterOuter k) (payload 6) l_st ∧
      l_ev.length = 2 ^ (k + 1) ∧
      l_st.length = 0 ∧
      weightSum l_ev = (2 : ℤ) ^ (k + 1) ∧
      weightSum l_st = 0 ∧
      weightSum l_ev ≠ weightSum l_st := by
  obtain ⟨l_ev, hev, hlen, hth⟩ := ev_iterOuter_payload6 k θ
  have hw : weightSum l_ev = (2 : ℤ) ^ (k + 1) := by
    rw [weightSum_eq_length_of_unit l_ev hth, hlen]
    push_cast
    rfl
  refine ⟨l_ev, [], hev, strictEv_iterOuter_payload6 k θ, hlen, rfl, hw, rfl, ?_⟩
  rw [hw]
  positivity

/-! ## Part 4: 53-Node Halting-Promise Divergence (`selfCall` on `selfData`) -/

/-- Canonical self-application program `run(id, id)`. -/
def selfCall : Fm := .run .id .id

/-- Malformed-tag self-application data tree (combined pair size 53 nodes with `selfCall.code`). -/
def selfData : Tree := .cons (.cons one (num 5)) (.cons Fm.id.code Fm.id.code)

theorem self_data_decoders :
    unary? selfData.hd = none ∧
    strictOfTree selfData = .fail ∧
    Fm.ofTree selfData = selfCall := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [strictOfTree, selfData, unary?, Tree.one]
  · simp [Fm.ofTree, selfData, selfCall, Fm.code, Tree.len, Tree.num, Tree.hd, Tree.tl]

private theorem excludes_self {A : Type} [CommRing A] {θ : List Bool → A}
    {f : Fm} {x : Tree} {l : List (Run A)}
    (accepted : Ev θ f x l) : f = selfCall → x = selfData → False := by
  induction accepted with
  | run ha hb _ _ _ ihcalls =>
    intro same arg
    cases same
    subst arg
    cases ha
    cases hb
    exact ihcalls (Run.det 1 selfData) (by simp) (Run.det 1 selfData) (by simp)
      self_data_decoders.2.2 rfl
  | _ => intro same; cases same

/-- **Counterexample 3 (53-Node Halting-Promise Split):**
On canonical program `selfCall = .run .id .id` and input `selfData` (combined size `53` nodes),
`StrictEv` halts cleanly with `[]`, whereas `Ev` admits no finite derivation (`¬ ∃ l, Ev θ selfCall selfData l`). -/
theorem claude_halting_promise_split {A : Type} [CommRing A] (θ : List Bool → A) :
    (Tree.cons selfCall.code selfData).size = 53 ∧
    Fm.ofTree selfCall.code = selfCall ∧
    strictOfTree selfCall.code = selfCall ∧
    StrictEv θ selfCall selfData [] ∧
    ¬ ∃ l, Ev θ selfCall selfData l := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · simp [Fm.ofTree, selfCall, Fm.code, Tree.len, Tree.num, Tree.hd, Tree.tl]
  · simp [strictOfTree, unary?, selfCall, Fm.code, Tree.num, Tree.hd, Tree.tl]
  · exact StrictEv.run (θ := θ) (L := fun _ _ => [])
      (StrictEv.id selfData) (StrictEv.id selfData) (by
        intro r hr s hs
        simp only [List.mem_singleton] at hr hs
        subst r; subst s
        change StrictEv θ (strictOfTree selfData) selfData []
        rw [self_data_decoders.2.1]
        exact StrictEv.fail _)
  · rintro ⟨l, h⟩
    exact excludes_self h rfl rfl

/-- Shared positive-branch AST building blocks reused in the 187-node K.1 witness. -/
def lowName : Tree := one
def useLow : Fm := .mul (.quote lowName)
def positiveBranch : Fm := .cons useLow useLow

/-! ## Part 6: Impossibility of Universal Data-Only Repair (`no_universal_data_only_repair`) -/

/-- A single head or tail navigation step in a read-only tree probe. -/
inductive ProbeStep where
  | hd
  | tl
deriving DecidableEq

/-- A finite path of `.hd` / `.tl` projections followed by a root nil emptiness test. -/
abbrev TreeProbe := List ProbeStep

/-- Boolean emptiness test at the root of a `Tree`. -/
def isNilTree : Tree → Bool
  | .nil => true
  | .cons _ _ => false

/-- Evaluate a read-only `TreeProbe` on a `Tree`. -/
def evalProbe : TreeProbe → Tree → Bool
  | [], t => isNilTree t
  | .hd :: ps, t => evalProbe ps t.hd
  | .tl :: ps, t => evalProbe ps t.tl

/-- Explicit `.run`-free read-only `Fm` realization of any `TreeProbe`:
navigates along `p` from the input tree and branches via `.ite _ (.quote .nil) (.quote Tree.one)`
so `cons` outputs `.nil` and `nil` outputs `Tree.one`. -/
def probeNavFm (acc : Fm) : TreeProbe → Fm
  | [] => acc
  | .hd :: ps => probeNavFm (.hd acc) ps
  | .tl :: ps => probeNavFm (.tl acc) ps

def probeToFm (p : TreeProbe) : Fm :=
  .ite (probeNavFm .id p) (.quote .nil) (.quote Tree.one)

/-- Finite head/tail emptiness probes separate all binary trees:
if two trees agree on every `TreeProbe`, they are identical. -/
theorem tree_eq_of_forall_probe_eq {t₁ t₂ : Tree}
    (h : ∀ p : TreeProbe, evalProbe p t₁ = evalProbe p t₂) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | nil =>
    cases t₂ with
    | nil => rfl
    | cons a₂ b₂ =>
      have h0 := h []
      simp [evalProbe, isNilTree] at h0
  | cons a₁ b₁ iha ihb =>
    cases t₂ with
    | nil =>
      have h0 := h []
      simp [evalProbe, isNilTree] at h0
    | cons a₂ b₂ =>
      have ha : a₁ = a₂ := iha (fun p => h (.hd :: p))
      have hb : b₁ = b₂ := ihb (fun p => h (.tl :: p))
      rw [ha, hb]

/-- **Impossibility of Universal Data-Only Repair:**
Any program-oblivious data rewrite `ρ : Tree → Tree` that preserves all finite head/tail
emptiness probes (`evalProbe p (ρ t) = evalProbe p t`) is the identity map `ρ = id`,
and therefore cannot eliminate malformed dynamic tags such as `payload 0` or `selfData`. -/
theorem no_universal_data_only_repair (ρ : Tree → Tree)
    (hpres : ∀ (p : TreeProbe) (t : Tree), evalProbe p (ρ t) = evalProbe p t) :
    (∀ t : Tree, ρ t = t) ∧
    ρ (payload 0) = payload 0 ∧
    ρ selfData = selfData ∧
    Fm.ofTree (ρ (payload 0)) ≠ strictOfTree (ρ (payload 0)) ∧
    Fm.ofTree (ρ selfData) ≠ strictOfTree (ρ selfData) := by
  have hid : ∀ t : Tree, ρ t = t := fun t =>
    tree_eq_of_forall_probe_eq (fun p => hpres p t)
  refine ⟨hid, hid (payload 0), hid selfData, ?_, ?_⟩
  · rw [hid (payload 0), upstream_tags.1, strict_rejects_payload 0]
    decide
  · rw [hid selfData, self_data_decoders.2.2, self_data_decoders.2.1]
    decide

/-! ## Part 7: Off-Ray Word Completion Extracts the Permanent vs. Row-Affine Window Completion -/

section PermanentCompletion

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- Permutation graph `{(i, σ(i))}` inside `V × V`. -/
def permGraph (s : Equiv.Perm V) : Finset (V × V) :=
  Finset.univ.image (fun i => (i, s i))

@[simp] theorem mem_permGraph (s : Equiv.Perm V) (i j : V) :
    (i, j) ∈ permGraph s ↔ s i = j := by simp [permGraph]

theorem card_permGraph (s : Equiv.Perm V) : (permGraph s).card = Fintype.card V := by
  unfold permGraph
  rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_univ]

theorem permGraph_injective : Function.Injective (permGraph (V := V)) := by
  intro s t h
  apply Equiv.ext
  intro i
  have hi : (i, s i) ∈ permGraph s := (mem_permGraph s i _).mpr rfl
  exact ((mem_permGraph t i _).mp (h ▸ hi)).symm

/-- An `n`-element subset of `V × V` hitting every row and every column is the graph of a unique
permutation, independent of field characteristic. -/
theorem matching_of_hits (a : Finset (V × V)) (hc : a.card = Fintype.card V)
    (hr : ∀ i, ∃ j, (i, j) ∈ a) (ht : ∀ j, ∃ i, (i, j) ∈ a) :
    ∃! s : Equiv.Perm V, permGraph s = a := by
  classical
  let row : a → V := fun e => e.val.1
  let col : a → V := fun e => e.val.2
  have heq : Fintype.card a = Fintype.card V := by simpa using hc
  have br : Function.Bijective row := (Fintype.bijective_iff_surjective_and_card row).mpr
    ⟨fun i => by obtain ⟨j, hj⟩ := hr i; exact ⟨⟨(i, j), hj⟩, rfl⟩, heq⟩
  have bc : Function.Bijective col := (Fintype.bijective_iff_surjective_and_card col).mpr
    ⟨fun j => by obtain ⟨i, hi⟩ := ht j; exact ⟨⟨(i, j), hi⟩, rfl⟩, heq⟩
  let er := Equiv.ofBijective row br
  let ec := Equiv.ofBijective col bc
  let s := er.symm.trans ec
  have edge (e : a) : s (row e) = col e := by
    change ec (er.symm (er e)) = ec e
    rw [Equiv.symm_apply_apply]
  have hg : permGraph s = a := by
    ext ⟨i, j⟩
    rw [mem_permGraph]
    constructor
    · intro hij
      obtain ⟨k, hk⟩ := hr i
      have hk' : s i = k := edge ⟨(i, k), hk⟩
      rwa [← hk', hij] at hk
    · intro h
      exact edge ⟨(i, j), h⟩
  exact ⟨s, hg, fun z hz => permGraph_injective (hz.trans hg.symm)⟩

/-- Row-times-column incidence multiplicity weight of an edge subset `a ⊆ V × V`. -/
def hitWeight [CommSemiring R] (a : Finset (V × V)) : R :=
  (∏ i : V, ((a.filter (fun e => e.1 = i)).card : R)) *
    ∏ j : V, ((a.filter (fun e => e.2 = j)).card : R)

theorem hitWeight_permGraph [CommSemiring R] (s : Equiv.Perm V) :
    hitWeight (R := R) (permGraph s) = 1 := by
  have hr (i : V) : (permGraph s).filter (fun e => e.1 = i) = {(i, s i)} := by
    ext ⟨u, v⟩
    simp [and_comm]
    rintro rfl
    exact eq_comm
  have hc (j : V) : (permGraph s).filter (fun e => e.2 = j) = {(s.symm j, j)} := by
    ext ⟨u, v⟩
    simp [Equiv.eq_symm_apply, and_comm]
    rintro rfl
    rfl
  simp [hitWeight, hr, hc]

theorem hitWeight_nonmatching [CommSemiring R] (a : Finset (V × V))
    (hc : a.card = Fintype.card V) (h : ¬∃ s, permGraph s = a) :
    hitWeight (R := R) a = 0 := by
  classical
  by_cases hr : ∀ i, ∃ j, (i, j) ∈ a
  · have missing : ¬∀ j, ∃ i, (i, j) ∈ a := fun ht =>
      h (matching_of_hits a hc hr ht).exists
    obtain ⟨j, hj⟩ := Classical.not_forall.mp missing
    have hz : a.filter (fun e => e.2 = j) = ∅ := by
      ext ⟨i, k⟩
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨ha, rfl⟩
      exact hj ⟨i, ha⟩
    unfold hitWeight
    have hz' : (∏ k : V, ((a.filter (fun e => e.2 = k)).card : R)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hz])
    rw [hz', mul_zero]
  · obtain ⟨i, hi⟩ := Classical.not_forall.mp hr
    have hz : a.filter (fun e => e.1 = i) = ∅ := by
      ext ⟨k, j⟩
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨ha, rfl⟩
      exact hi ⟨j, ha⟩
    unfold hitWeight
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hz]), zero_mul]

theorem weighted_support_sum_eq_permanent [CommSemiring R] (x : Matrix V V R) :
    ∑ a ∈ (Finset.univ : Finset (V × V)).powersetCard (Fintype.card V),
        hitWeight (R := R) a * ∏ e ∈ a, x e.1 e.2 = x.permanent := by
  classical
  let g := (Finset.univ : Finset (Equiv.Perm V)).image permGraph
  have sub : g ⊆ (Finset.univ : Finset (V × V)).powersetCard (Fintype.card V) := by
    intro a ha
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_permGraph s⟩
  calc
    _ = ∑ a ∈ g, hitWeight (R := R) a * ∏ e ∈ a, x e.1 e.2 := by
      symm
      apply Finset.sum_subset sub
      intro a ha hg
      have hn : ¬∃ s, permGraph s = a := by
        rintro ⟨s, hs⟩
        exact hg (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, hs⟩)
      rw [hitWeight_nonmatching a (Finset.mem_powersetCard.mp ha).2 hn, zero_mul]
    _ = x.transpose.permanent := by
      dsimp [g]
      rw [Finset.sum_image (fun _ _ _ _ h => permGraph_injective h)]
      apply Finset.sum_congr rfl
      intro s _
      rw [hitWeight_permGraph, one_mul]
      unfold permGraph
      rw [Finset.prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]
      rfl
    _ = x.permanent := Matrix.permanent_transpose _

/-- **Off-Ray Word Completion Obstruction (`off_ray_completion_extracts_permanent`):**
Over every `CommSemiring R` (including every characteristic), the degree-`|V|` univariate
coefficient of the marked binary-word support polynomial extracts `Matrix.permanent x`
from off-code supports. -/
theorem off_ray_completion_extracts_permanent [CommSemiring R] (x : Matrix V V R) :
    (∑ a ∈ (Finset.univ : Finset (V × V)).powerset,
      Polynomial.monomial a.card (hitWeight (R := R) a * ∏ e ∈ a, x e.1 e.2)).coeff
      (Fintype.card V) = x.permanent := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, eq_comm]
  rw [← weighted_support_sum_eq_permanent x, Finset.powersetCard_eq_filter, Finset.sum_filter]

/-- Scaled canonical ray matrix `t • c_w` on `m + 1` rows (`Fin (m + 1)`) and columns `Option Bool`
(`some a` for binary letter `a : Bool`, `none` for end-of-word marker `#`) for a binary word
`w : Fin ℓ.val → Bool` of length `ℓ ≤ m`. -/
def canonicalRayMatrix {R : Type*} [CommSemiring R] {m : ℕ}
    (t : R) (ℓ : Fin (m + 1)) (w : Fin ℓ.val → Bool) (r : Fin (m + 1)) : Option Bool → R
  | some a => if h : r.val < ℓ.val then (if w ⟨r.val, h⟩ = a then t else 0) else 0
  | none => if r.val = ℓ.val then t else 0

/-- Canonical binary-word polynomial `W_b(Z) = ∑_{ℓ ≤ m} ∑_{u ∈ {0,1}^ℓ} b(ℓ, u) Z_{ℓ, #} ∏_{i < ℓ} Z_{i, u_i}`
summing over all binary words of length `< N` (`N = m + 1`). -/
def canonicalWordPoly {R : Type*} [CommSemiring R] {m : ℕ}
    (b : (ℓ : Fin (m + 1)) → (Fin ℓ.val → Bool) → R)
    (Z : Fin (m + 1) → Option Bool → R) : R :=
  ∑ ℓ : Fin (m + 1), ∑ u : Fin ℓ.val → Bool,
    b ℓ u * Z ℓ none * ∏ i : Fin ℓ.val, Z ⟨i.val, Nat.lt_trans i.isLt ℓ.isLt⟩ (some (u i))

private theorem canonicalWordPoly_on_ray {R : Type*} [CommSemiring R] {m : ℕ}
    (b : (ℓ : Fin (m + 1)) → (Fin ℓ.val → Bool) → R)
    (t : R) (ℓ : Fin (m + 1)) (w : Fin ℓ.val → Bool) :
    canonicalWordPoly b (canonicalRayMatrix t ℓ w) = b ℓ w * t ^ (ℓ.val + 1) := by
  unfold canonicalWordPoly
  rw [Finset.sum_eq_single ℓ]
  · rw [Finset.sum_eq_single w]
    · have hend : canonicalRayMatrix t ℓ w ℓ none = t := by
        simp [canonicalRayMatrix]
      have hprod :
          (∏ i : Fin ℓ.val,
            canonicalRayMatrix t ℓ w ⟨i.val, Nat.lt_trans i.isLt ℓ.isLt⟩ (some (w i))) =
            t ^ ℓ.val := by
        have hfac : ∀ i : Fin ℓ.val,
            canonicalRayMatrix t ℓ w ⟨i.val, Nat.lt_trans i.isLt ℓ.isLt⟩ (some (w i)) = t := by
          intro i
          simp [canonicalRayMatrix, i.isLt]
        simp [hfac]
      rw [hend, hprod]
      ring
    · intro u _ huw
      have hex : ∃ i : Fin ℓ.val, w i ≠ u i := by
        by_contra! hall
        exact huw (funext fun i => (hall i).symm)
      obtain ⟨i, hne⟩ := hex
      have hzero :
          (∏ k : Fin ℓ.val,
            canonicalRayMatrix t ℓ w ⟨k.val, Nat.lt_trans k.isLt ℓ.isLt⟩ (some (u k))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [canonicalRayMatrix, i.isLt, hne]
      rw [hzero, mul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ w))
  · intro ℓ' _ hne
    have hval : ℓ'.val ≠ ℓ.val := fun hv => hne (Fin.ext hv)
    have hend : canonicalRayMatrix t ℓ w ℓ' none = 0 := by
      simp [canonicalRayMatrix, hval]
    apply Finset.sum_eq_zero
    intro u _
    rw [hend, mul_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ ℓ))

theorem cellRow_lt {n : ℕ} (i j : Fin n) : i.val * n + j.val < n * n + 1 := by
  have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n i.isLt
  have h2 : i.val * n + j.val < (i.val + 1) * n := by
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := by ring
  omega

/-- Homogeneous degree-`(n^2 + 1)` polynomial
`P_n(Z) = Z_{n^2, #}^((n - 1)^2) * (∏_{i < n} ∑_{j < n} Z_{(i, j), 1}) * (∏_{j < n} ∑_{i < n} Z_{(i, j), 1})`
from Theorem 3.1 (`m = n^2`, `N = n^2 + 1`). -/
def permRayPoly {R : Type*} [CommSemiring R] (n : ℕ)
    (Z : Fin (n * n + 1) → Option Bool → R) : R :=
  Z (Fin.last (n * n)) none ^ ((n - 1) ^ 2) *
    (∏ i : Fin n, ∑ j : Fin n, Z ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true)) *
    (∏ j : Fin n, ∑ i : Fin n, Z ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true))

/-- **Canonical-Ray Polynomial Agreement of `permRayPoly` (`permRayPoly_agrees_on_canonicalRay`):**
For every `n ≥ 2` (`m = n^2`, `N = m + 1`), scalar `t : R`, and binary word `w` of length
`ℓ ≤ n^2` (`ℓ < N`), `permRayPoly n` agrees identically along the canonical ray `t • c_w` with the
canonical word polynomial `W_b(t • c_w)` determined by its point evaluations `b(k, u) = P_n(c_u)`:
shorter words (`ℓ < n^2`) vanish via `Z_{n^2, #} = 0`, while length-`n^2` words scale by
`t^((n - 1)^2 + 2n) = t^(n^2 + 1)`. -/
theorem permRayPoly_agrees_on_canonicalRay {R : Type*} [CommSemiring R]
    {n : ℕ} (hn : 2 ≤ n) (t : R) (ℓ : Fin (n * n + 1)) (w : Fin ℓ.val → Bool) :
    let b : (k : Fin (n * n + 1)) → (Fin k.val → Bool) → R :=
      fun k u => permRayPoly n (canonicalRayMatrix 1 k u)
    permRayPoly n (canonicalRayMatrix t ℓ w) =
      canonicalWordPoly b (canonicalRayMatrix t ℓ w) := by
  intro b
  rw [canonicalWordPoly_on_ray]
  dsimp only [b]
  have hpow_ne : (n - 1) ^ 2 ≠ 0 := by
    have h1 : 1 ≤ n - 1 := by omega
    have hsq : 1 ≤ (n - 1) ^ 2 := by nlinarith
    omega
  by_cases hlast : ℓ.val = n * n
  · have hscale : ∀ r : Fin (n * n + 1), ∀ col : Option Bool,
        canonicalRayMatrix t ℓ w r col = t * canonicalRayMatrix (1 : R) ℓ w r col := by
      intro r col
      cases col with
      | none =>
        dsimp [canonicalRayMatrix]
        split_ifs <;> simp
      | some a =>
        dsimp [canonicalRayMatrix]
        by_cases hr : r.val < ℓ.val
        · simp only [hr, ↓reduceDIte]
          split_ifs <;> simp
        · simp [hr]
    have hrow :
        (∏ i : Fin n, ∑ j : Fin n,
          canonicalRayMatrix t ℓ w ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true)) =
        t ^ n * (∏ i : Fin n, ∑ j : Fin n,
          canonicalRayMatrix (1 : R) ℓ w ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true)) := by
      simp_rw [hscale, ← Finset.mul_sum]
      rw [Finset.prod_mul_distrib]
      simp
    have hcol :
        (∏ j : Fin n, ∑ i : Fin n,
          canonicalRayMatrix t ℓ w ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true)) =
        t ^ n * (∏ j : Fin n, ∑ i : Fin n,
          canonicalRayMatrix (1 : R) ℓ w ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true)) := by
      simp_rw [hscale, ← Finset.mul_sum]
      rw [Finset.prod_mul_distrib]
      simp
    have hend_t : canonicalRayMatrix t ℓ w (Fin.last (n * n)) none = t := by
      simp [canonicalRayMatrix, Fin.last, hlast]
    have hend_1 : canonicalRayMatrix (1 : R) ℓ w (Fin.last (n * n)) none = 1 := by
      simp [canonicalRayMatrix, Fin.last, hlast]
    have hexp : (n - 1) ^ 2 + n + n = ℓ.val + 1 := by
      rw [hlast]
      rcases n with _ | _ | k
      · omega
      · omega
      · have hsub : k + 1 + 1 - 1 = k + 1 := by omega
        rw [hsub]
        ring
    unfold permRayPoly
    rw [hend_t, hend_1, one_pow, one_mul, hrow, hcol]
    calc t ^ ((n - 1) ^ 2) *
          (t ^ n * ∏ i : Fin n, ∑ j : Fin n,
            canonicalRayMatrix (1 : R) ℓ w ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true)) *
          (t ^ n * ∏ j : Fin n, ∑ i : Fin n,
            canonicalRayMatrix (1 : R) ℓ w ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true))
        = ((∏ i : Fin n, ∑ j : Fin n,
            canonicalRayMatrix (1 : R) ℓ w ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true)) *
           (∏ j : Fin n, ∑ i : Fin n,
            canonicalRayMatrix (1 : R) ℓ w ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true))) *
          (t ^ ((n - 1) ^ 2) * t ^ n * t ^ n) := by ring
      _ = ((∏ i : Fin n, ∑ j : Fin n,
            canonicalRayMatrix (1 : R) ℓ w ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true)) *
           (∏ j : Fin n, ∑ i : Fin n,
            canonicalRayMatrix (1 : R) ℓ w ⟨i.val * n + j.val, cellRow_lt i j⟩ (some true))) *
          t ^ (ℓ.val + 1) := by
            rw [← pow_add, ← pow_add, hexp]
  · have hne : n * n ≠ ℓ.val := fun heq => hlast heq.symm
    have hend_t : canonicalRayMatrix t ℓ w (Fin.last (n * n)) none = 0 := by
      simp [canonicalRayMatrix, Fin.last, hne]
    have hend_1 : canonicalRayMatrix (1 : R) ℓ w (Fin.last (n * n)) none = 0 := by
      simp [canonicalRayMatrix, Fin.last, hne]
    unfold permRayPoly
    rw [hend_t, hend_1, zero_pow hpow_ne]
    simp

end PermanentCompletion

/-! ## Part 8: Constructive Truncated-Series Shared-DAG Window-Repair Formalization -/

section TruncatedSeriesWindowRepair

/-- Truncated univariate power-series ring `R[u] / (u^(ℓ + 1))` represented by its `ℓ + 1`
coefficients `Fin (ℓ + 1) → R` in degrees `0, 1, ..., ℓ`. -/
abbrev TruncSeries (R : Type*) (ℓ : ℕ) := Fin (ℓ + 1) → R

/-- Scalar `c` embedded as a degree-`0` constant in `TruncSeries R ℓ`. -/
def truncConst {R : Type*} [Zero R] (ℓ : ℕ) (c : R) : TruncSeries R ℓ :=
  fun k => if k.val = 0 then c else 0

/-- Multiplicative unit `1` in `TruncSeries R ℓ`. -/
def truncOne {R : Type*} [Zero R] [One R] (ℓ : ℕ) : TruncSeries R ℓ :=
  truncConst ℓ 1

/-- Coefficient-wise addition in `TruncSeries R ℓ` (`ℓ + 1` scalar additions in `R`). -/
def truncAdd {R : Type*} [Add R] {ℓ : ℕ} (a b : TruncSeries R ℓ) : TruncSeries R ℓ :=
  fun k => a k + b k

/-- Truncated Cauchy multiplication modulo `u^(ℓ + 1)`:
`(truncMul a b) k = ∑_{i=0}^k a_i * b_{k - i}` for `0 ≤ k ≤ ℓ`. -/
def truncMul {R : Type*} [CommSemiring R] {ℓ : ℕ}
    (a b : TruncSeries R ℓ) : TruncSeries R ℓ :=
  fun k =>
    ∑ i : Fin (k.val + 1),
      a ⟨i.val, by omega⟩ * b ⟨k.val - i.val, by omega⟩

theorem truncMul_comm {R : Type*} [CommSemiring R] {ℓ : ℕ}
    (a b : TruncSeries R ℓ) : truncMul a b = truncMul b a := by
  funext k
  unfold truncMul
  let rev : Fin (k.val + 1) ≃ Fin (k.val + 1) :=
    { toFun := fun i => ⟨k.val - i.val, by omega⟩
      invFun := fun i => ⟨k.val - i.val, by omega⟩
      left_inv := fun i => by ext; dsimp; omega
      right_inv := fun i => by ext; dsimp; omega }
  refine Fintype.sum_equiv rev _ _ (fun i => ?_)
  dsimp [rev]
  have hsub : k.val - (k.val - i.val) = i.val := by omega
  have hidx : (⟨k.val - (k.val - i.val), by omega⟩ : Fin (ℓ + 1)) = ⟨i.val, by omega⟩ := by
    ext; exact hsub
  rw [hidx, mul_comm]

/-- Projection `Polynomial R → TruncSeries R ℓ` reading coefficients `0 .. ℓ` (`mod u^(ℓ + 1)`). -/
def toTruncSeries {R : Type*} [Semiring R] (ℓ : ℕ) (p : Polynomial R) : TruncSeries R ℓ :=
  fun k => p.coeff k.val

theorem toTruncSeries_mul {R : Type*} [CommSemiring R] (ℓ : ℕ) (p q : Polynomial R) :
    toTruncSeries ℓ (p * q) = truncMul (toTruncSeries ℓ p) (toTruncSeries ℓ q) := by
  funext k
  simp only [toTruncSeries, truncMul, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) k.val]
  exact (Fin.sum_univ_eq_sum_range (fun i => p.coeff i * q.coeff (k.val - i)) (k.val + 1)).symm

/-- Linear row-sum perturbation series `1 + u * δ` in `TruncSeries R ℓ`. -/
def oneAddU {R : Type*} [CommRing R] (δ : R) (ℓ : ℕ) : TruncSeries R ℓ :=
  fun k => if k.val = 0 then 1 else if k.val = 1 then δ else 0

/-- Division-free truncated geometric inverse `geomInv(δ, ℓ) = ∑_{k=0}^ℓ (-δ)^k u^k`,
valid over every `CommRing R` (including positive characteristic without scalar division). -/
def geomInv {R : Type*} [CommRing R] (δ : R) (ℓ : ℕ) : TruncSeries R ℓ :=
  fun k => (-δ) ^ k.val

/-- **Division-Free Truncated Geometric Inverse Identity (`oneAddU_truncMul_geomInv`):**
Over every `CommRing R`, `(1 + u * δ) * geomInv(δ, ℓ) ≡ 1 (mod u^(ℓ + 1))` in `TruncSeries R ℓ`. -/
theorem oneAddU_truncMul_geomInv {R : Type*} [CommRing R] (δ : R) (ℓ : ℕ) :
    truncMul (oneAddU δ ℓ) (geomInv δ ℓ) = truncOne ℓ := by
  funext ⟨k, hk⟩
  rcases k with _ | m
  · simp [truncMul, oneAddU, geomInv, truncOne, truncConst]
  · simp only [truncMul, truncOne, truncConst, Nat.succ_ne_zero, ↓reduceIte]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htail :
        ∑ x : Fin m,
          oneAddU δ ℓ ⟨x.val + 1 + 1, by omega⟩ *
            geomInv δ ℓ ⟨m + 1 - (x.val + 1 + 1), by omega⟩ = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp [oneAddU]
    simp only [Fin.val_zero, Fin.val_succ]
    rw [htail, add_zero]
    simp only [oneAddU, geomInv, Nat.succ_ne_zero, ↓reduceIte]
    change 1 * (-δ) ^ (m + 1 - 0) + δ * (-δ) ^ (m + 1 - 1) = 0
    have hm1 : m + 1 - 1 = m := by omega
    have hm0 : m + 1 - 0 = m + 1 := by omega
    rw [hm1, hm0, pow_succ']
    ring

/-- Commuted division-free geometric inverse identity `geomInv(δ, ℓ) * (1 + u * δ) ≡ 1`. -/
theorem geomInv_truncMul_oneAddU {R : Type*} [CommRing R] (δ : R) (ℓ : ℕ) :
    truncMul (geomInv δ ℓ) (oneAddU δ ℓ) = truncOne ℓ := by
  rw [truncMul_comm, oneAddU_truncMul_geomInv]

/-- Exact scalar ring operation count (additions + multiplications) of one `truncMul` at order `ℓ`:
`∑_{k=0}^ℓ ((k + 1) + k) = (ℓ + 1)^2`. -/
theorem truncMul_scalar_ops_eq_sq (ℓ : ℕ) :
    (∑ k ∈ Finset.range (ℓ + 1), ((k + 1) + k)) = (ℓ + 1) ^ 2 := by
  induction ℓ with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Total scalar ring operation envelope for running truncated-series window evaluation of an
`L`-gate clause circuit across all `N` target word lengths `ℓ ∈ {0, ..., N - 1}` (`mod u^(ℓ + 1)`). -/
def windowRepairCircuitOps (N L : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range N, L * (ℓ + 1) ^ 2

/-! ### Shared Straight-Line / DAG Arithmetic Circuits (`DAGCircuit`) in `TruncSeries R ℓ` -/

/-- Single gate at topological index `k` in a shared straight-line / DAG arithmetic circuit.
Binary gates `add i j` and `mul i j` reference arbitrary earlier wire indices `i, j : Fin k`,
supporting unrestricted fan-out reuse without syntax-tree blowup. -/
inductive DAGStep (V R : Type*) (k : ℕ) where
  | var (v : V)
  | const (c : R)
  | add (i j : Fin k)
  | mul (i j : Fin k)
deriving DecidableEq

/-- Shared `L`-gate straight-line / DAG arithmetic circuit over variables `V` and scalars `R`. -/
abbrev DAGCircuit (V R : Type*) (L : ℕ) := (k : Fin L) → DAGStep V R k.val

namespace DAGStep

/-- Boolean predicate identifying addition gates. -/
def isAdd {V R : Type*} {k : ℕ} : DAGStep V R k → Bool
  | .add _ _ => true
  | _ => false

/-- Boolean predicate identifying multiplication gates. -/
def isMul {V R : Type*} {k : ℕ} : DAGStep V R k → Bool
  | .mul _ _ => true
  | _ => false

end DAGStep

namespace DAGCircuit

/-- Generic topological memoized evaluator for `DAGCircuit V R L`: evaluates each wire `0 .. L - 1`
**at most once**, storing earlier wire outputs in a lookup table `Fin L → S`. -/
def evalTable {V R S : Type*} (onVar : V → S) (onConst : R → S) (onAdd onMul : S → S → S) :
    {L : ℕ} → DAGCircuit V R L → (Fin L → S)
  | 0, _ => fun k => Fin.elim0 k
  | L + 1, C =>
    let prev := evalTable onVar onConst onAdd onMul (fun k : Fin L => C k.castSucc)
    let lastVal : S :=
      match C (Fin.last L) with
      | .var v => onVar v
      | .const c => onConst c
      | .add i j => onAdd (prev i) (prev j)
      | .mul i j => onMul (prev i) (prev j)
    Fin.snoc prev lastVal

/-- Structure-preserving commute principle for memoized `DAGCircuit.evalTable` across any projection map. -/
theorem map_evalTable {V R S₁ S₂ : Type*}
    (π : S₁ → S₂)
    (onVar₁ : V → S₁) (onConst₁ : R → S₁) (onAdd₁ onMul₁ : S₁ → S₁ → S₁)
    (onVar₂ : V → S₂) (onConst₂ : R → S₂) (onAdd₂ onMul₂ : S₂ → S₂ → S₂)
    (hVar : ∀ v, π (onVar₁ v) = onVar₂ v)
    (hConst : ∀ c, π (onConst₁ c) = onConst₂ c)
    (hAdd : ∀ a b, π (onAdd₁ a b) = onAdd₂ (π a) (π b))
    (hMul : ∀ a b, π (onMul₁ a b) = onMul₂ (π a) (π b)) :
    ∀ {L : ℕ} (C : DAGCircuit V R L) (k : Fin L),
      π (evalTable onVar₁ onConst₁ onAdd₁ onMul₁ C k) =
        evalTable onVar₂ onConst₂ onAdd₂ onMul₂ C k
  | 0, _, k => Fin.elim0 k
  | L + 1, C, k => by
    let C_init : DAGCircuit V R L := fun i => C i.castSucc
    have ih := fun i : Fin L =>
      map_evalTable π onVar₁ onConst₁ onAdd₁ onMul₁ onVar₂ onConst₂ onAdd₂ onMul₂
        hVar hConst hAdd hMul C_init i
    refine Fin.lastCases ?_ ?_ k
    · simp only [evalTable, Fin.snoc_last]
      cases hlast : C (Fin.last L) with
      | var v => exact hVar v
      | const c => exact hConst c
      | add i j => rw [hAdd, ih i, ih j]
      | mul i j => rw [hMul, ih i, ih j]
    · intro i
      simp only [evalTable, Fin.snoc_castSucc]
      exact ih i

/-- Scalar wire-table evaluation of a shared `DAGCircuit V R L` in any `CommSemiring R`. -/
def eval {V R : Type*} [CommSemiring R] (env : V → R) {L : ℕ} (C : DAGCircuit V R L) :
    Fin L → R :=
  evalTable env id (· + ·) (· * ·) C

/-- Formal polynomial wire-table evaluation of a shared `DAGCircuit V R L` in `Polynomial R`. -/
noncomputable def evalPoly {V R : Type*} [CommSemiring R] (env : V → Polynomial R)
    {L : ℕ} (C : DAGCircuit V R L) : Fin L → Polynomial R :=
  evalTable env Polynomial.C (· + ·) (· * ·) C

/-- Memoized truncated power-series wire-table evaluation of a shared `DAGCircuit V R L` in
`TruncSeries R ℓ` (`mod u^(ℓ + 1)`), evaluating every shared DAG gate **exactly once**. -/
def evalTrunc {V R : Type*} [CommSemiring R] (ℓ : ℕ) (env : V → TruncSeries R ℓ)
    {L : ℕ} (C : DAGCircuit V R L) : Fin L → TruncSeries R ℓ :=
  evalTable env (truncConst ℓ) truncAdd truncMul C

/-- Count of addition gates in a shared `L`-gate `DAGCircuit`. -/
def addGates {V R : Type*} {L : ℕ} (C : DAGCircuit V R L) : ℕ :=
  ((Finset.univ : Finset (Fin L)).filter (fun k => (C k).isAdd = true)).card

/-- Count of multiplication gates in a shared `L`-gate `DAGCircuit`. -/
def mulGates {V R : Type*} {L : ℕ} (C : DAGCircuit V R L) : ℕ :=
  ((Finset.univ : Finset (Fin L)).filter (fun k => (C k).isMul = true)).card

/-- In any `L`-gate `DAGCircuit`, `addGates + mulGates ≤ L`. -/
theorem addGates_add_mulGates_le {V R : Type*} {L : ℕ} (C : DAGCircuit V R L) :
    C.addGates + C.mulGates ≤ L := by
  unfold addGates mulGates
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin L)).filter (fun k => (C k).isAdd = true))
      ((Finset.univ : Finset (Fin L)).filter (fun k => (C k).isMul = true)) := by
    rw [Finset.disjoint_filter]
    intro k _ h1 h2
    cases hck : C k <;> simp [DAGStep.isAdd, DAGStep.isMul, hck] at h1 h2
  rw [← Finset.card_union_of_disjoint hdisj]
  calc (((Finset.univ : Finset (Fin L)).filter (fun k => (C k).isAdd = true)) ∪
          ((Finset.univ : Finset (Fin L)).filter (fun k => (C k).isMul = true))).card
      ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = L := by simp

end DAGCircuit

/-- **Shared-DAG Truncated-Series Evaluation Exactness (`dagEvalTrunc_eq_toTruncSeries_evalPoly`):**
For every shared straight-line circuit `C : DAGCircuit V R L`, wire `out : Fin L`, and polynomial
input assignment `env : V → Polynomial R`, memoized `TruncSeries R ℓ` evaluation agrees identically
with the degree-`0 .. ℓ` coefficients of `(C.evalPoly env) out`. -/
theorem dagEvalTrunc_eq_toTruncSeries_evalPoly {V R : Type*} [CommSemiring R]
    {L : ℕ} (ℓ : ℕ) (C : DAGCircuit V R L) (out : Fin L) (env : V → Polynomial R) :
    C.evalTrunc ℓ (fun v => toTruncSeries ℓ (env v)) out =
      toTruncSeries ℓ (C.evalPoly env out) := by
  symm
  exact DAGCircuit.map_evalTable (toTruncSeries ℓ)
    env Polynomial.C (· + ·) (· * ·)
    (fun v => toTruncSeries ℓ (env v)) (truncConst ℓ) truncAdd truncMul
    (fun _ => rfl)
    (fun c => by funext k; simp [toTruncSeries, truncConst, Polynomial.coeff_C])
    (fun a b => by funext k; simp [toTruncSeries, truncAdd])
    (fun a b => toTruncSeries_mul ℓ a b)
    C out

/-- Exact scalar ring operation count of memoized `DAGCircuit.evalTrunc` at truncation order `ℓ`
(each shared DAG gate is evaluated once: `ℓ + 1` ops per `add`, `(ℓ + 1)^2` ops per `mul`). -/
def dagTruncOps {V R : Type*} {L : ℕ} (C : DAGCircuit V R L) (ℓ : ℕ) : ℕ :=
  C.addGates * (ℓ + 1) + C.mulGates * (ℓ + 1) ^ 2

/-- **Shared-DAG Single-Window Operation Bound (`dagTruncOps_le_size_mul_sq`):**
Evaluating any shared `L`-gate `DAGCircuit` in `TruncSeries R ℓ` uses at most `L * (ℓ + 1)^2`
scalar ring operations, regardless of fan-out reuse or exponential syntax-tree unfolding. -/
theorem dagTruncOps_le_size_mul_sq {V R : Type*} {L : ℕ} (C : DAGCircuit V R L) (ℓ : ℕ) :
    dagTruncOps C ℓ ≤ L * (ℓ + 1) ^ 2 := by
  unfold dagTruncOps
  have hlin : ℓ + 1 ≤ (ℓ + 1) ^ 2 := by nlinarith
  have h1 : C.addGates * (ℓ + 1) ≤ C.addGates * (ℓ + 1) ^ 2 := Nat.mul_le_mul_left _ hlin
  have hgates : C.addGates + C.mulGates ≤ L := C.addGates_add_mulGates_le
  calc C.addGates * (ℓ + 1) + C.mulGates * (ℓ + 1) ^ 2
      ≤ C.addGates * (ℓ + 1) ^ 2 + C.mulGates * (ℓ + 1) ^ 2 := Nat.add_le_add_right h1 _
    _ = (C.addGates + C.mulGates) * (ℓ + 1) ^ 2 := by ring
    _ ≤ L * (ℓ + 1) ^ 2 := Nat.mul_le_mul_right _ hgates

/-- **Shared-DAG All-Window `O(N^3 L)` Operation Bound (`dagWindowRepairOps_le_cubic`):**
Across all `N` length windows `ℓ ∈ {0, ..., N - 1}`, evaluating any shared `L`-gate `DAGCircuit`
in `TruncSeries R ℓ` uses at most `windowRepairCircuitOps N L ≤ N^3 * L` scalar ring operations. -/
theorem dagWindowRepairOps_le_cubic {V R : Type*} {L : ℕ} (N : ℕ) (C : DAGCircuit V R L) :
    (∑ ℓ ∈ Finset.range N, dagTruncOps C ℓ) ≤ windowRepairCircuitOps N L ∧
    windowRepairCircuitOps N L ≤ N ^ 3 * L := by
  refine ⟨?_, ?_⟩
  · unfold windowRepairCircuitOps
    apply Finset.sum_le_sum
    intro ℓ _
    exact dagTruncOps_le_size_mul_sq C ℓ
  · unfold windowRepairCircuitOps
    calc (∑ ℓ ∈ Finset.range N, L * (ℓ + 1) ^ 2)
        ≤ ∑ _ℓ ∈ Finset.range N, (L * N ^ 2) := by
          apply Finset.sum_le_sum
          intro ℓ hℓ
          have hle : ℓ + 1 ≤ N := Finset.mem_range.mp hℓ
          exact Nat.mul_le_mul_left L (Nat.pow_le_pow_left hle 2)
      _ = N * (L * N ^ 2) := by simp
      _ = N ^ 3 * L := by ring

/-- Auxiliary per-window setup & unnormalization scalar ring operation envelope across `ℓ < N`
for alphabet size `q`: row sums (`ℓ * q`), row geometric-inverse power tables (`ℓ * (ℓ + 1)`),
prefix polynomial accumulation `∏_{i < ℓ} (1 + u * δ_i)` and output multiplication + `u = 1`
coefficient summation (`2 * (ℓ + 1)^2`). -/
def windowInputPrepOps (N q : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range N, (ℓ * q + ℓ * (ℓ + 1) + 2 * (ℓ + 1) ^ 2)

/-- **Auxiliary Window Preparation Operation Bound (`windowInputPrepOps_le`):**
All row-sum, geometric-inverse, prefix-product, and `u = 1` readout operations across `ℓ < N`
are bounded by `3 * N^3 + N^2 * q` (`O(N^3 + N^2 q)`). -/
theorem windowInputPrepOps_le (N q : ℕ) :
    windowInputPrepOps N q ≤ 3 * N ^ 3 + N ^ 2 * q := by
  unfold windowInputPrepOps
  calc (∑ ℓ ∈ Finset.range N, (ℓ * q + ℓ * (ℓ + 1) + 2 * (ℓ + 1) ^ 2))
      ≤ ∑ _ℓ ∈ Finset.range N, (N * q + 3 * N ^ 2) := by
        apply Finset.sum_le_sum
        intro ℓ hℓ
        have hle : ℓ + 1 ≤ N := Finset.mem_range.mp hℓ
        have hℓN : ℓ ≤ N := by omega
        have h1 : ℓ * q ≤ N * q := Nat.mul_le_mul_right q hℓN
        have h2 : ℓ * (ℓ + 1) ≤ N ^ 2 := by nlinarith
        have h3 : 2 * (ℓ + 1) ^ 2 ≤ 2 * N ^ 2 :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hle 2)
        omega
    _ = N * (N * q + 3 * N ^ 2) := by simp
    _ = 3 * N ^ 3 + N ^ 2 * q := by ring

/-! ### Complete Length-`ℓ` Deformed Window Specialization with Terminal-Row Letter Zeroing -/

/-- Canonical degree-`≤ ℓ` polynomial lift of `s : TruncSeries R ℓ`. -/
noncomputable def ofTruncSeries {R : Type*} [Semiring R] {ℓ : ℕ}
    (s : TruncSeries R ℓ) : Polynomial R :=
  ∑ k : Fin (ℓ + 1), Polynomial.monomial k.val (s k)

theorem toTruncSeries_ofTruncSeries {R : Type*} [Semiring R] {ℓ : ℕ}
    (s : TruncSeries R ℓ) : toTruncSeries ℓ (ofTruncSeries s) = s := by
  funext m
  simp only [toTruncSeries, ofTruncSeries, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro b _ hbm
    have hne : b.val ≠ m.val := fun h => hbm (Fin.ext h)
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ m))

theorem truncMul_eq_toTruncSeries_mul {R : Type*} [CommSemiring R] {ℓ : ℕ}
    (a b : TruncSeries R ℓ) :
    truncMul a b = toTruncSeries ℓ (ofTruncSeries a * ofTruncSeries b) := by
  rw [toTruncSeries_mul, toTruncSeries_ofTruncSeries, toTruncSeries_ofTruncSeries]

theorem truncMul_assoc {R : Type*} [CommSemiring R] {ℓ : ℕ}
    (a b c : TruncSeries R ℓ) :
    truncMul (truncMul a b) c = truncMul a (truncMul b c) := by
  calc truncMul (truncMul a b) c
      = truncMul (toTruncSeries ℓ (ofTruncSeries a * ofTruncSeries b))
          (toTruncSeries ℓ (ofTruncSeries c)) := by
            rw [truncMul_eq_toTruncSeries_mul a b, toTruncSeries_ofTruncSeries c]
    _ = toTruncSeries ℓ ((ofTruncSeries a * ofTruncSeries b) * ofTruncSeries c) :=
          (toTruncSeries_mul ℓ _ _).symm
    _ = toTruncSeries ℓ (ofTruncSeries a * (ofTruncSeries b * ofTruncSeries c)) := by
          rw [mul_assoc]
    _ = truncMul (toTruncSeries ℓ (ofTruncSeries a))
          (toTruncSeries ℓ (ofTruncSeries b * ofTruncSeries c)) :=
          toTruncSeries_mul ℓ _ _
    _ = truncMul a (truncMul b c) := by
          rw [toTruncSeries_ofTruncSeries a, ← truncMul_eq_toTruncSeries_mul b c]

theorem truncMul_one {R : Type*} [CommSemiring R] {ℓ : ℕ}
    (a : TruncSeries R ℓ) : truncMul a (truncOne ℓ) = a := by
  have h1 : truncOne (R := R) ℓ = toTruncSeries ℓ 1 := by
    funext ⟨k, hk⟩
    rcases k with _ | m <;> simp [truncOne, truncConst, toTruncSeries, Polynomial.coeff_one]
  rw [h1, ← toTruncSeries_ofTruncSeries a, ← toTruncSeries_mul, mul_one,
    toTruncSeries_ofTruncSeries]

theorem one_truncMul {R : Type*} [CommSemiring R] {ℓ : ℕ}
    (a : TruncSeries R ℓ) : truncMul (truncOne ℓ) a = a := by
  rw [truncMul_comm, truncMul_one]

/-- Iterated product in `TruncSeries R ℓ` across `Fin m`. -/
def truncFinProd {R : Type*} [CommSemiring R] {ℓ : ℕ} :
    {m : ℕ} → (Fin m → TruncSeries R ℓ) → TruncSeries R ℓ
  | 0, _ => truncOne ℓ
  | _ + 1, f => truncMul (f 0) (truncFinProd (fun i => f i.succ))

theorem truncFinProd_toTruncSeries {R : Type*} [CommSemiring R] (ℓ : ℕ)
    {m : ℕ} (p : Fin m → Polynomial R) :
    truncFinProd (fun i => toTruncSeries ℓ (p i)) =
      toTruncSeries ℓ (∏ i : Fin m, p i) := by
  induction m with
  | zero =>
    funext ⟨k, hk⟩
    rcases k with _ | n <;>
      simp [truncFinProd, truncOne, truncConst, toTruncSeries, Polynomial.coeff_one]
  | succ m ih =>
    rw [truncFinProd, ih, ← toTruncSeries_mul, Fin.prod_univ_succ]

theorem truncFinProd_mul_distrib {R : Type*} [CommSemiring R] {ℓ m : ℕ}
    (f g : Fin m → TruncSeries R ℓ) :
    truncMul (truncFinProd f) (truncFinProd g) =
      truncFinProd (fun i => truncMul (f i) (g i)) := by
  induction m with
  | zero => simp [truncFinProd, truncMul_one]
  | succ m ih =>
    simp only [truncFinProd]
    rw [← ih]
    calc truncMul (truncMul (f 0) (truncFinProd fun i => f i.succ))
            (truncMul (g 0) (truncFinProd fun i => g i.succ))
        = truncMul (f 0) (truncMul (truncFinProd fun i => f i.succ)
            (truncMul (g 0) (truncFinProd fun i => g i.succ))) := truncMul_assoc _ _ _
      _ = truncMul (f 0) (truncMul (truncMul (truncFinProd fun i => f i.succ) (g 0))
            (truncFinProd fun i => g i.succ)) := by
              rw [← truncMul_assoc (truncFinProd _) (g 0)]
      _ = truncMul (f 0) (truncMul (truncMul (g 0) (truncFinProd fun i => f i.succ))
            (truncFinProd fun i => g i.succ)) := by
              rw [truncMul_comm (truncFinProd _) (g 0)]
      _ = truncMul (f 0) (truncMul (g 0) (truncMul (truncFinProd fun i => f i.succ)
            (truncFinProd fun i => g i.succ))) := by
              rw [truncMul_assoc (g 0)]
      _ = truncMul (truncMul (f 0) (g 0)) (truncMul (truncFinProd fun i => f i.succ)
            (truncFinProd fun i => g i.succ)) := (truncMul_assoc _ _ _).symm

/-- Summing coefficients `0 .. ℓ` of `toTruncSeries ℓ p` for any polynomial `p` of degree `≤ ℓ`
recovers `p.eval 1` with zero truncation loss. -/
theorem sum_toTruncSeries_eq_eval_one {R : Type*} [CommSemiring R] {ℓ : ℕ}
    {p : Polynomial R} (hp : p.natDegree ≤ ℓ) :
    (∑ k : Fin (ℓ + 1), toTruncSeries ℓ p k) = p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [one_pow, mul_one, toTruncSeries]
  exact Fin.sum_univ_eq_sum_range (fun k => p.coeff k) (ℓ + 1)

/-- Linear degree-`≤ 1` deformed numerator series `[a = b0] + u * (Y_a - [a = b0])` in `TruncSeries R ℓ`. -/
def deformedLetterNumer {A R : Type*} [DecidableEq A] [CommRing R]
    (b0 : A) (Y_row : A → R) (ℓ : ℕ) (a : A) : TruncSeries R ℓ :=
  let base : R := if a = b0 then 1 else 0
  fun k => if k.val = 0 then base else if k.val = 1 then Y_row a - base else 0

/-- Single-row normalized `TruncSeries R ℓ` factor on active prefix rows `i < ℓ`:
`none` (omitted row) contributes `1`; `some (inl a)` (letter `a`) contributes
`([a = b0] + u * (Y_{i, a} - [a = b0])) * geomInv(S_i - 1, ℓ)`; `some (inr ())` (end marker `#`
before row `ℓ`) is zeroed (`0`). -/
def prefixRowTruncFactor {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]
    (b0 : A) (Y_row : A → R) (ℓ : ℕ) : Option (A ⊕ Unit) → TruncSeries R ℓ
  | none => truncOne ℓ
  | some (Sum.inl a) =>
    truncMul (deformedLetterNumer b0 Y_row ℓ a) (geomInv ((∑ b : A, Y_row b) - 1) ℓ)
  | some (Sum.inr _) => fun _ => 0

/-- True degree-`≤ 1` polynomial factor in `R[u]` obtained on prefix row `i < ℓ` after multiplying
`prefixRowTruncFactor` by `(1 + u * (S_i - 1))`. -/
noncomputable def unnormPrefixRowPoly {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]
    (b0 : A) (Y_row : A → R) : Option (A ⊕ Unit) → Polynomial R
  | none => 1 + Polynomial.C ((∑ b : A, Y_row b) - 1) * Polynomial.X
  | some (Sum.inl a) =>
    let base : R := if a = b0 then 1 else 0
    Polynomial.C base + Polynomial.C (Y_row a - base) * Polynomial.X
  | some (Sum.inr _) => 0

/-- Multiplying `prefixRowTruncFactor` by `oneAddU (S_i - 1) ℓ` in `TruncSeries R ℓ` cancels
`geomInv` on occupied letter rows and introduces `1 + u * (S_i - 1)` on omitted rows. -/
theorem prefixRowTruncFactor_mul_oneAddU {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]
    (b0 : A) (Y_row : A → R) (ℓ : ℕ) (req : Option (A ⊕ Unit)) :
    truncMul (prefixRowTruncFactor b0 Y_row ℓ req) (oneAddU ((∑ b : A, Y_row b) - 1) ℓ) =
      toTruncSeries ℓ (unnormPrefixRowPoly b0 Y_row req) := by
  cases req with
  | none =>
    rw [prefixRowTruncFactor, one_truncMul]
    funext ⟨k, hk⟩
    rcases k with _ | _ | m <;>
      simp [oneAddU, unnormPrefixRowPoly, toTruncSeries, Polynomial.coeff_one,
        Polynomial.coeff_C, Polynomial.coeff_X]
  | some s =>
    cases s with
    | inl a =>
      dsimp [prefixRowTruncFactor]
      rw [truncMul_assoc, geomInv_truncMul_oneAddU, truncMul_one]
      funext ⟨k, hk⟩
      by_cases hab : a = b0 <;>
        (rcases k with _ | _ | m <;>
          simp [deformedLetterNumer, unnormPrefixRowPoly, toTruncSeries, hab,
            Polynomial.coeff_one, Polynomial.coeff_C, Polynomial.coeff_X])
    | inr _ =>
      funext k
      simp [prefixRowTruncFactor, unnormPrefixRowPoly, truncMul, toTruncSeries]

theorem natDegree_unnormPrefixRowPoly_le_one {A R : Type*} [Fintype A] [DecidableEq A]
    [CommRing R] (b0 : A) (Y_row : A → R) (req : Option (A ⊕ Unit)) :
    (unnormPrefixRowPoly b0 Y_row req).natDegree ≤ 1 := by
  cases req with
  | none =>
    have h1 : (1 : Polynomial R) = Polynomial.C 1 := by simp
    rw [unnormPrefixRowPoly, h1]
    apply (Polynomial.natDegree_add_le _ _).trans
    simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
    exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
  | some s =>
    cases s with
    | inl a =>
      dsimp [unnormPrefixRowPoly]
      apply (Polynomial.natDegree_add_le _ _).trans
      simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    | inr _ =>
      simp [unnormPrefixRowPoly]

/-- Terminal-row (`i = ℓ`) specialization `Y_{ℓ, #} = 1` and **`Y_{ℓ, a} = 0` for all letters `a`**:
omitted row `none` and end-marker `some (inr ())` evaluate to `1`, while every letter selector
`some (inl a)` in row `ℓ` is annihilated (`0`). -/
def terminalRowFactor {A R : Type*} [CommSemiring R] : Option (A ⊕ Unit) → R
  | none => 1
  | some (Sum.inl _) => 0
  | some (Sum.inr _) => 1

/-- Suffix-row (`i > ℓ`) specialization `Y_{i, ·} = 0`: every variable selector (both letters and
end-markers) is zeroed, while omitted rows `none` contribute `1`. -/
def suffixRowFactor {A R : Type*} [CommSemiring R] : Option (A ⊕ Unit) → R
  | none => 1
  | some _ => 0

/-- Full `N`-row single-monomial evaluation in `TruncSeries R ℓ` at target window length `ℓ < N`:
combines scalar coefficient `c`, `terminalRowFactor` at row `ℓ` (`Y_{ℓ, a} = 0`, `Y_{ℓ, #} = 1`),
`suffixRowFactor` at all rows `i > ℓ` (`Y_{i, ·} = 0`), and `prefixRowTruncFactor` across `i < ℓ`. -/
def monomialWindowTruncEval {N : ℕ} {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]
    (b0 : A) (Y_letter : Fin N → A → R) (ℓ : ℕ) (hℓ : ℓ < N)
    (c : R) (req : Fin N → Option (A ⊕ Unit)) : TruncSeries R ℓ :=
  let scalarGate : R :=
    c * terminalRowFactor (req ⟨ℓ, hℓ⟩) *
      ∏ i ∈ (Finset.univ : Finset (Fin N)).filter (fun i => ℓ < i.val), suffixRowFactor (req i)
  let prefSeries : TruncSeries R ℓ :=
    truncFinProd (fun i : Fin ℓ =>
      let idx : Fin N := ⟨i.val, Nat.lt_trans i.isLt hℓ⟩
      prefixRowTruncFactor b0 (Y_letter idx) ℓ (req idx))
  fun k => scalarGate * prefSeries k

/-- Value of row `i : Fin N` of selector `Option (A ⊕ Unit)` on the canonical 0-1 indicator matrix
`c_w` of a length-`ℓ` word `w : Fin ℓ → A` (which sets `(i, inl (w_i)) = 1` for `i < ℓ`,
`(ℓ, inr ()) = 1`, `(ℓ, inl a) = 0` for all `a`, and all entries in rows `> ℓ` to `0`). -/
def canonicalWordIndicatorRow {N : ℕ} {A R : Type*} [DecidableEq A] [CommSemiring R]
    (ℓ : ℕ) (w : Fin ℓ → A) (i : Fin N) : Option (A ⊕ Unit) → R
  | none => 1
  | some (Sum.inl a) =>
    if h : i.val < ℓ then (if w ⟨i.val, h⟩ = a then 1 else 0) else 0
  | some (Sum.inr _) =>
    if i.val = ℓ then 1 else 0

/-- Coefficient `b_ℓ(w) = P_clause(c_w)` of a row-affine clause polynomial `(c, req)` evaluated on
the canonical 0-1 word indicator `c_w` of `w : Fin ℓ → A`. -/
def clauseCanonicalWordCoeff {N : ℕ} {J A R : Type*} [Fintype J] [DecidableEq A] [CommSemiring R]
    (req : J → Fin N → Option (A ⊕ Unit)) (c : J → R) (ℓ : ℕ) (w : Fin ℓ → A) : R :=
  ∑ j : J, c j * ∏ i : Fin N, canonicalWordIndicatorRow ℓ w i (req j i)

private theorem eval_one_unnormPrefixRowPoly_eq_sum_words {A R : Type*}
    [Fintype A] [DecidableEq A] [CommRing R]
    (b0 : A) (Y_row : A → R) (req : Option (A ⊕ Unit)) :
    (unnormPrefixRowPoly b0 Y_row req).eval 1 =
      ∑ a : A,
        (match req with
         | none => 1
         | some (Sum.inl b) => if a = b then (1 : R) else 0
         | some (Sum.inr _) => 0) * Y_row a := by
  cases req with
  | none =>
    simp only [unnormPrefixRowPoly, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, one_mul, mul_one]
    ring
  | some s =>
    cases s with
    | inl b =>
      simp only [unnormPrefixRowPoly, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, mul_one, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    | inr _ =>
      simp [unnormPrefixRowPoly]

/-- **Complete Length-`ℓ` Window Specialization & Terminal-Row Letter-Zeroing Theorem
(`row_affine_length_window_specialization`):**
Over every `CommRing R`, for any row-affine clause polynomial `(c, req)` over `N` rows and alphabet
`A ⊕ Unit`, and any target length `ℓ < N`:
1. Evaluating in `TruncSeries R ℓ` (`mod u^(ℓ + 1)`) with normalized deformed series on rows `< ℓ`,
   **`Y_{ℓ, #} = 1` and `Y_{ℓ, a} = 0` (for all letters `a ∈ A`) on terminal row `ℓ`**, and `0` on
   all rows `> ℓ`,
2. Multiplying in `TruncSeries R ℓ` by the prefix denominator product `∏_{i < ℓ} (1 + u * (S_i - 1))`,
3. Summing the `ℓ + 1` coefficients (evaluating at `u = 1`), and multiplying by `Y_{ℓ, #}`
recovers the **exact** length-`ℓ` canonical word polynomial
`∑_{w : Fin ℓ → A} b_ℓ(w) * Y_{ℓ, #} * ∏_{i < ℓ} Y_{i, w_i}`. -/
theorem row_affine_length_window_specialization {N : ℕ} {J A R : Type*}
    [Fintype J] [Fintype A] [DecidableEq A] [CommRing R]
    (b0 : A) (Y_letter : Fin N → A → R) (Y_end : Fin N → R)
    (ℓ : ℕ) (hℓ : ℓ < N)
    (req : J → Fin N → Option (A ⊕ Unit)) (c : J → R) :
    let clauseSeries : TruncSeries R ℓ :=
      fun k => ∑ j : J, monomialWindowTruncEval b0 Y_letter ℓ hℓ (c j) (req j) k
    let prefixDenom : TruncSeries R ℓ :=
      truncFinProd (fun i : Fin ℓ =>
        let idx : Fin N := ⟨i.val, Nat.lt_trans i.isLt hℓ⟩
        oneAddU ((∑ a : A, Y_letter idx a) - 1) ℓ)
    let unnormalized : TruncSeries R ℓ := truncMul clauseSeries prefixDenom
    Y_end ⟨ℓ, hℓ⟩ * (∑ k : Fin (ℓ + 1), unnormalized k) =
      ∑ w : Fin ℓ → A,
        clauseCanonicalWordCoeff req c ℓ w * Y_end ⟨ℓ, hℓ⟩ *
          ∏ i : Fin ℓ, Y_letter ⟨i.val, Nat.lt_trans i.isLt hℓ⟩ (w i) := by
  intro clauseSeries prefixDenom unnormalized
  have hlin_mul : ∀ (s : R) (a b : TruncSeries R ℓ) (k : Fin (ℓ + 1)),
      truncMul (fun m => s * a m) b k = s * truncMul a b k := by
    intro s a b k
    unfold truncMul
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hsum_mul : ∀ k : Fin (ℓ + 1),
      unnormalized k =
        ∑ j : J, truncMul (monomialWindowTruncEval b0 Y_letter ℓ hℓ (c j) (req j)) prefixDenom k := by
    intro k
    dsimp [unnormalized, clauseSeries, truncMul]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  simp_rw [hsum_mul]
  rw [Finset.sum_comm]
  have hmonom : ∀ j : J,
      (∑ k : Fin (ℓ + 1),
        truncMul (monomialWindowTruncEval b0 Y_letter ℓ hℓ (c j) (req j)) prefixDenom k) =
      ∑ w : Fin ℓ → A,
        (c j * ∏ i : Fin N, canonicalWordIndicatorRow ℓ w i (req j i)) *
          ∏ i : Fin ℓ, Y_letter ⟨i.val, Nat.lt_trans i.isLt hℓ⟩ (w i) := by
    intro j
    let idxOf (i : Fin ℓ) : Fin N := ⟨i.val, Nat.lt_trans i.isLt hℓ⟩
    let S_gt : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter (fun i => ℓ < i.val)
    let scalarGate : R :=
      c j * terminalRowFactor (req j ⟨ℓ, hℓ⟩) * ∏ i ∈ S_gt, suffixRowFactor (req j i)
    let prefSeries : TruncSeries R ℓ :=
      truncFinProd (fun i : Fin ℓ => prefixRowTruncFactor b0 (Y_letter (idxOf i)) ℓ (req j (idxOf i)))
    have hpull :
        (∑ k : Fin (ℓ + 1),
          truncMul (monomialWindowTruncEval b0 Y_letter ℓ hℓ (c j) (req j)) prefixDenom k) =
        scalarGate * (∑ k : Fin (ℓ + 1), truncMul prefSeries prefixDenom k) := by
      change (∑ k : Fin (ℓ + 1), truncMul (fun m => scalarGate * prefSeries m) prefixDenom k) = _
      simp_rw [hlin_mul, ← Finset.mul_sum]
    rw [hpull]
    have hcancel : truncMul prefSeries prefixDenom =
        toTruncSeries ℓ (∏ i : Fin ℓ, unnormPrefixRowPoly b0 (Y_letter (idxOf i)) (req j (idxOf i))) := by
      dsimp [prefSeries, prefixDenom]
      rw [truncFinProd_mul_distrib]
      have hpoint : (fun i : Fin ℓ =>
          truncMul (prefixRowTruncFactor b0 (Y_letter (idxOf i)) ℓ (req j (idxOf i)))
            (oneAddU ((∑ a : A, Y_letter (idxOf i) a) - 1) ℓ)) =
          (fun i : Fin ℓ =>
            toTruncSeries ℓ (unnormPrefixRowPoly b0 (Y_letter (idxOf i)) (req j (idxOf i)))) := by
        funext i
        exact prefixRowTruncFactor_mul_oneAddU b0 (Y_letter (idxOf i)) ℓ (req j (idxOf i))
      rw [hpoint, truncFinProd_toTruncSeries]
    have hdeg :
        (∏ i : Fin ℓ, unnormPrefixRowPoly b0 (Y_letter (idxOf i)) (req j (idxOf i))).natDegree ≤ ℓ := by
      calc (∏ i : Fin ℓ, unnormPrefixRowPoly b0 (Y_letter (idxOf i)) (req j (idxOf i))).natDegree
          ≤ ∑ _i : Fin ℓ, 1 := by
              apply (Polynomial.natDegree_prod_le _ _).trans
              apply Finset.sum_le_sum
              intro i _
              exact natDegree_unnormPrefixRowPoly_le_one b0 (Y_letter (idxOf i)) (req j (idxOf i))
        _ = ℓ := by simp
    have heval_prod :
        (∏ i : Fin ℓ, unnormPrefixRowPoly b0 (Y_letter (idxOf i)) (req j (idxOf i))).eval 1 =
        ∏ i : Fin ℓ, (unnormPrefixRowPoly b0 (Y_letter (idxOf i)) (req j (idxOf i))).eval 1 := by
      rw [← Polynomial.coe_evalRingHom, map_prod]
    rw [hcancel, sum_toTruncSeries_eq_eval_one hdeg, heval_prod]
    simp_rw [eval_one_unnormPrefixRowPoly_eq_sum_words b0]
    rw [Fintype.prod_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    -- Partition `∏ i : Fin N` into `i.val < ℓ`, `i.val = ℓ`, and `ℓ < i.val`:
    let S_lt : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter (fun i => i.val < ℓ)
    let S_eq : Finset (Fin N) := {⟨ℓ, hℓ⟩}
    have hdisj1 : Disjoint S_lt S_eq := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      rintro ⟨_, hlt⟩
      exact Nat.ne_of_lt hlt rfl
    have hdisj2 : Disjoint (S_lt ∪ S_eq) S_gt := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      have hgt : ℓ < i.val := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hlt | heq
      · have := (Finset.mem_filter.mp hlt).2
        omega
      · rw [Finset.mem_singleton] at heq
        subst heq
        simp at hgt
    have hunion : (S_lt ∪ S_eq) ∪ S_gt = (Finset.univ : Finset (Fin N)) := by
      ext i
      simp only [S_lt, S_eq, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton, iff_true]
      rcases lt_trichotomy i.val ℓ with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · exact Or.inl (Or.inr (Fin.ext heq))
      · exact Or.inr hgt
    have hprod_N :
        (∏ i : Fin N, canonicalWordIndicatorRow (R := R) ℓ w i (req j i)) =
          (∏ i ∈ S_lt, canonicalWordIndicatorRow (R := R) ℓ w i (req j i)) *
          terminalRowFactor (R := R) (req j ⟨ℓ, hℓ⟩) *
          (∏ i ∈ S_gt, suffixRowFactor (R := R) (req j i)) := by
      conv_lhs => rw [← hunion]
      rw [Finset.prod_union hdisj2, Finset.prod_union hdisj1, Finset.prod_singleton]
      have hterm_eq : canonicalWordIndicatorRow (R := R) ℓ w ⟨ℓ, hℓ⟩ (req j ⟨ℓ, hℓ⟩) =
          terminalRowFactor (R := R) (req j ⟨ℓ, hℓ⟩) := by
        cases hreq : req j ⟨ℓ, hℓ⟩ with
        | none => rfl
        | some s =>
          cases s with
          | inl a => simp [canonicalWordIndicatorRow, terminalRowFactor]
          | inr _ => simp [canonicalWordIndicatorRow, terminalRowFactor]
      have hsuff_eq :
          (∏ i ∈ S_gt, canonicalWordIndicatorRow (R := R) ℓ w i (req j i)) =
          (∏ i ∈ S_gt, suffixRowFactor (R := R) (req j i)) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hgt : ℓ < i.val := (Finset.mem_filter.mp hi).2
        have hnot_lt : ¬ (i.val < ℓ) := by omega
        have hne_eq : i.val ≠ ℓ := by omega
        cases req j i with
        | none => rfl
        | some s =>
          cases s <;> simp [canonicalWordIndicatorRow, suffixRowFactor, hnot_lt, hne_eq]
      rw [hterm_eq, hsuff_eq, mul_assoc]
    have hprod_lt :
        (∏ i ∈ S_lt, canonicalWordIndicatorRow (R := R) ℓ w i (req j i)) =
        ∏ i : Fin ℓ, canonicalWordIndicatorRow (R := R) ℓ w (idxOf i) (req j (idxOf i)) := by
      symm
      apply Finset.prod_bij (fun (i : Fin ℓ) _ => idxOf i)
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) heq)
      · intro i hi
        have hlt : i.val < ℓ := (Finset.mem_filter.mp hi).2
        exact ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    have hpref_match :
        (∏ i : Fin ℓ,
          (match req j (idxOf i) with
           | none => 1
           | some (Sum.inl b) => if w i = b then (1 : R) else 0
           | some (Sum.inr _) => 0) * Y_letter (idxOf i) (w i)) =
        (∏ i : Fin ℓ, canonicalWordIndicatorRow ℓ w (idxOf i) (req j (idxOf i))) *
          (∏ i : Fin ℓ, Y_letter (idxOf i) (w i)) := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      have hi_lt : (idxOf i).val < ℓ := i.isLt
      have hi_ne : (idxOf i).val ≠ ℓ := Nat.ne_of_lt i.isLt
      cases req j (idxOf i) with
      | none => simp [canonicalWordIndicatorRow]
      | some s =>
        cases s with
        | inl b =>
          have hfin : (⟨(idxOf i).val, hi_lt⟩ : Fin ℓ) = i := Fin.ext rfl
          simp [canonicalWordIndicatorRow, hi_lt, hfin]
        | inr _ =>
          simp [canonicalWordIndicatorRow, hi_ne]
    rw [hpref_match, hprod_N, hprod_lt]
    dsimp [scalarGate]
    ring
  simp_rw [hmonom]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  unfold clauseCanonicalWordCoeff
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Polynomial selector factor in `Polynomial R` assigned to `Option (A ⊕ Unit)` on row `r : Fin N`
at target window length `ℓ < N`: normalized deformed degree-`≤ ℓ + 1` polynomial on active prefix
rows `r < ℓ`, `Y_{ℓ, #} = 1` and `Y_{ℓ, a} = 0` on terminal row `ℓ`, and `0` on rows `r > ℓ`. -/
noncomputable def windowRowPolyFactor {N : ℕ} {A R : Type*}
    [Fintype A] [DecidableEq A] [CommRing R]
    (b0 : A) (Y_letter : Fin N → A → R) (ℓ : ℕ) (r : Fin N) :
    Option (A ⊕ Unit) → Polynomial R
  | none => 1
  | some (Sum.inl a) =>
    if r.val < ℓ then
      let base : R := if a = b0 then 1 else 0
      (Polynomial.C base + Polynomial.C (Y_letter r a - base) * Polynomial.X) *
        ofTruncSeries (geomInv ((∑ b : A, Y_letter r b) - 1) ℓ)
    else 0
  | some (Sum.inr _) =>
    if r.val = ℓ then 1 else 0

private theorem toTruncSeries_monomialWindowPoly_eq {N : ℕ} {A R : Type*}
    [Fintype A] [DecidableEq A] [CommRing R]
    (b0 : A) (Y_letter : Fin N → A → R) (ℓ : ℕ) (hℓ : ℓ < N)
    (c_j : R) (req_j : Fin N → Option (A ⊕ Unit)) :
    toTruncSeries ℓ
        (Polynomial.C c_j * ∏ r : Fin N, windowRowPolyFactor b0 Y_letter ℓ r (req_j r)) =
      monomialWindowTruncEval b0 Y_letter ℓ hℓ c_j req_j := by
  let idxOf (i : Fin ℓ) : Fin N := ⟨i.val, Nat.lt_trans i.isLt hℓ⟩
  let S_lt : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter (fun r => r.val < ℓ)
  let S_eq : Finset (Fin N) := {⟨ℓ, hℓ⟩}
  let S_gt : Finset (Fin N) := (Finset.univ : Finset (Fin N)).filter (fun r => ℓ < r.val)
  have hdisj1 : Disjoint S_lt S_eq := by
    rw [Finset.disjoint_singleton_right, Finset.mem_filter]
    rintro ⟨_, hlt⟩
    exact Nat.ne_of_lt hlt rfl
  have hdisj2 : Disjoint (S_lt ∪ S_eq) S_gt := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    have hgt : ℓ < r.val := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hlt | heq
    · have := (Finset.mem_filter.mp hlt).2
      omega
    · rw [Finset.mem_singleton] at heq
      subst heq
      simp at hgt
  have hunion : (S_lt ∪ S_eq) ∪ S_gt = (Finset.univ : Finset (Fin N)) := by
    ext r
    simp only [S_lt, S_eq, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, iff_true]
    rcases lt_trichotomy r.val ℓ with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inl (Or.inr (Fin.ext heq))
    · exact Or.inr hgt
  have hsplit_prod :
      (∏ r : Fin N, windowRowPolyFactor b0 Y_letter ℓ r (req_j r)) =
        (∏ i : Fin ℓ, windowRowPolyFactor b0 Y_letter ℓ (idxOf i) (req_j (idxOf i))) *
        Polynomial.C (terminalRowFactor (R := R) (req_j ⟨ℓ, hℓ⟩) *
          ∏ r ∈ S_gt, suffixRowFactor (R := R) (req_j r)) := by
    conv_lhs => rw [← hunion]
    rw [Finset.prod_union hdisj2, Finset.prod_union hdisj1, Finset.prod_singleton]
    have hlt_bij :
        (∏ r ∈ S_lt, windowRowPolyFactor b0 Y_letter ℓ r (req_j r)) =
        ∏ i : Fin ℓ, windowRowPolyFactor b0 Y_letter ℓ (idxOf i) (req_j (idxOf i)) := by
      symm
      apply Finset.prod_bij (fun (i : Fin ℓ) _ => idxOf i)
      · intro i _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
      · intro i₁ _ i₂ _ heq
        exact Fin.ext (congrArg (Fin.val : Fin N → ℕ) heq)
      · intro r hr
        have hlt : r.val < ℓ := (Finset.mem_filter.mp hr).2
        exact ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    have hterm_C :
        windowRowPolyFactor b0 Y_letter ℓ ⟨ℓ, hℓ⟩ (req_j ⟨ℓ, hℓ⟩) =
        Polynomial.C (terminalRowFactor (R := R) (req_j ⟨ℓ, hℓ⟩)) := by
      cases req_j ⟨ℓ, hℓ⟩ with
      | none => simp [windowRowPolyFactor, terminalRowFactor]
      | some s =>
        cases s <;> simp [windowRowPolyFactor, terminalRowFactor]
    have hsuff_C :
        (∏ r ∈ S_gt, windowRowPolyFactor b0 Y_letter ℓ r (req_j r)) =
        Polynomial.C (∏ r ∈ S_gt, suffixRowFactor (R := R) (req_j r)) := by
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro r hr
      have hgt : ℓ < r.val := (Finset.mem_filter.mp hr).2
      have hnot_lt : ¬ (r.val < ℓ) := by omega
      have hne_eq : r.val ≠ ℓ := by omega
      cases req_j r with
      | none => simp [windowRowPolyFactor, suffixRowFactor]
      | some s =>
        cases s <;> simp [windowRowPolyFactor, suffixRowFactor, hnot_lt, hne_eq]
    rw [hlt_bij, hterm_C, hsuff_C, mul_assoc, ← map_mul]
  rw [hsplit_prod]
  let scalarGate : R :=
    c_j * terminalRowFactor (R := R) (req_j ⟨ℓ, hℓ⟩) *
      ∏ r ∈ S_gt, suffixRowFactor (R := R) (req_j r)
  have hrearrange :
      Polynomial.C c_j *
          ((∏ i : Fin ℓ, windowRowPolyFactor b0 Y_letter ℓ (idxOf i) (req_j (idxOf i))) *
            Polynomial.C (terminalRowFactor (R := R) (req_j ⟨ℓ, hℓ⟩) *
              ∏ r ∈ S_gt, suffixRowFactor (R := R) (req_j r))) =
        Polynomial.C scalarGate *
          (∏ i : Fin ℓ, windowRowPolyFactor b0 Y_letter ℓ (idxOf i) (req_j (idxOf i))) := by
    simp only [scalarGate, map_mul]
    ring
  rw [hrearrange]
  have hC_mul : ∀ (s : R) (p : Polynomial R),
      toTruncSeries ℓ (Polynomial.C s * p) = fun k => s * toTruncSeries ℓ p k := by
    intro s p
    funext k
    simp [toTruncSeries, Polynomial.coeff_C_mul]
  rw [hC_mul, ← truncFinProd_toTruncSeries]
  have hpref_eq :
      (fun i : Fin ℓ =>
        toTruncSeries ℓ (windowRowPolyFactor b0 Y_letter ℓ (idxOf i) (req_j (idxOf i)))) =
      (fun i : Fin ℓ =>
        prefixRowTruncFactor b0 (Y_letter (idxOf i)) ℓ (req_j (idxOf i))) := by
    funext i
    have hi_lt : (idxOf i).val < ℓ := i.isLt
    have hi_ne : (idxOf i).val ≠ ℓ := Nat.ne_of_lt i.isLt
    cases req_j (idxOf i) with
    | none =>
      funext ⟨k, hk⟩
      rcases k with _ | m <;>
        simp [windowRowPolyFactor, prefixRowTruncFactor, truncOne, truncConst,
          toTruncSeries, Polynomial.coeff_one]
    | some s =>
      cases s with
      | inl a =>
        simp only [windowRowPolyFactor, prefixRowTruncFactor, hi_lt, ↓reduceIte]
        rw [toTruncSeries_mul, toTruncSeries_ofTruncSeries]
        congr 1
        funext ⟨k, hk⟩
        by_cases hab : a = b0 <;>
          (rcases k with _ | _ | m <;>
            simp [deformedLetterNumer, toTruncSeries, hab,
              Polynomial.coeff_one, Polynomial.coeff_C, Polynomial.coeff_X])
      | inr _ =>
        funext k
        simp [windowRowPolyFactor, prefixRowTruncFactor, toTruncSeries, hi_ne]
  rw [hpref_eq]
  rfl

/-- **End-to-End Shared-DAG Truncated-Series Window-Repair Theorem
(`dag_row_affine_length_window_repair_exact`):**
Combines `dagEvalTrunc_eq_toTruncSeries_evalPoly` with `row_affine_length_window_specialization`:
for any shared straight-line circuit `C : DAGCircuit V R L` and output wire `out : Fin L` whose
polynomial evaluation under the length-`ℓ` window assignment `polyEnv` equals the row-affine clause
polynomial `(c, req)`, running memoized `DAGCircuit.evalTrunc ℓ` on the truncated input series
`fun v => toTruncSeries ℓ (polyEnv v)`, multiplying by `∏_{i < ℓ} (1 + u * (S_i - 1))` in
`TruncSeries R ℓ`, summing the `ℓ + 1` coefficients, and multiplying by `Y_end ⟨ℓ, hℓ⟩` recovers
the exact length-`ℓ` canonical word polynomial
`∑_{w : Fin ℓ → A} b_ℓ(w) * Y_{ℓ, #} * ∏_{i < ℓ} Y_{i, w_i}`. -/
theorem dag_row_affine_length_window_repair_exact {N L : ℕ} {V J A R : Type*}
    [Fintype J] [Fintype A] [DecidableEq A] [CommRing R]
    (C : DAGCircuit V R L) (out : Fin L) (polyEnv : V → Polynomial R)
    (b0 : A) (Y_letter : Fin N → A → R) (Y_end : Fin N → R)
    (ℓ : ℕ) (hℓ : ℓ < N)
    (req : J → Fin N → Option (A ⊕ Unit)) (c : J → R)
    (hC : C.evalPoly polyEnv out =
      ∑ j : J, Polynomial.C (c j) * ∏ r : Fin N, windowRowPolyFactor b0 Y_letter ℓ r (req j r)) :
    let truncEnv : V → TruncSeries R ℓ := fun v => toTruncSeries ℓ (polyEnv v)
    let prefixDenom : TruncSeries R ℓ :=
      truncFinProd (fun i : Fin ℓ =>
        let idx : Fin N := ⟨i.val, Nat.lt_trans i.isLt hℓ⟩
        oneAddU ((∑ a : A, Y_letter idx a) - 1) ℓ)
    Y_end ⟨ℓ, hℓ⟩ *
        (∑ k : Fin (ℓ + 1), truncMul (C.evalTrunc ℓ truncEnv out) prefixDenom k) =
      ∑ w : Fin ℓ → A,
        clauseCanonicalWordCoeff req c ℓ w * Y_end ⟨ℓ, hℓ⟩ *
          ∏ i : Fin ℓ, Y_letter ⟨i.val, Nat.lt_trans i.isLt hℓ⟩ (w i) := by
  intro truncEnv prefixDenom
  have hdag : C.evalTrunc ℓ truncEnv out =
      fun k => ∑ j : J, monomialWindowTruncEval b0 Y_letter ℓ hℓ (c j) (req j) k := by
    dsimp [truncEnv]
    rw [dagEvalTrunc_eq_toTruncSeries_evalPoly, hC]
    funext k
    simp only [toTruncSeries, Polynomial.finsetSum_coeff]
    apply Finset.sum_congr rfl
    intro j _
    exact congrFun (toTruncSeries_monomialWindowPoly_eq b0 Y_letter ℓ hℓ (c j) (req j)) k
  rw [hdag]
  exact row_affine_length_window_specialization b0 Y_letter Y_end ℓ hℓ req c

end TruncatedSeriesWindowRepair

/-! ## Part 9: Tally-Owner Dyadic Monomial-Curve Collapse & Finite-Field Kernel (Appendices K.4–K.6) -/

section TallyOwnerDyadicMonomialCollapse

/-- Dyadic tally-owner exponent weight `∑_{i < b} 2^i * e_i` mapping a `b`-block exponent tuple `e`
to its total univariate degree along the dyadic monomial curve `X_i = ξ^(2^i)`. -/
def dyadicTallyWeight (b : ℕ) (e : Fin b → ℕ) : ℕ :=
  ∑ i : Fin b, 2 ^ (i : ℕ) * e i

private theorem dyadicTallyWeight_succ (b : ℕ) (e : Fin (b + 1) → ℕ) :
    dyadicTallyWeight (b + 1) e =
      dyadicTallyWeight b (fun i : Fin b => e i.castSucc) + 2 ^ b * e (Fin.last b) := by
  unfold dyadicTallyWeight
  rw [Fin.sum_univ_castSucc]
  simp

/-- **Bounded Digit-Box Cardinality (`dyadic_digit_box_card`):**
The ambient `b`-block exponent box `Fin b → Fin (M + 1)` of per-block degrees `0 ≤ e_i ≤ M`
has exact cardinality `(M + 1)^b`. -/
theorem dyadic_digit_box_card (b M : ℕ) :
    Fintype.card (Fin b → Fin (M + 1)) = (M + 1) ^ b := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Dyadic Tally-Weight Upper Envelope (`dyadicTallyWeight_le`):**
Every `b`-block exponent tuple `e : Fin b → Fin (M + 1)` has dyadic weight at most `M * (2^b - 1)`. -/
theorem dyadicTallyWeight_le (b M : ℕ) (e : Fin b → Fin (M + 1)) :
    dyadicTallyWeight b (fun i => (e i).val) ≤ M * (2 ^ b - 1) := by
  induction b with
  | zero =>
    simp [dyadicTallyWeight]
  | succ b ih =>
    rw [dyadicTallyWeight_succ]
    have h1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have hpow : 2 ^ (b + 1) - 1 = (2 ^ b - 1) + 2 ^ b := by
      rw [pow_succ']
      omega
    rw [hpow, Nat.mul_add]
    have hlast : (e (Fin.last b)).val ≤ M := Nat.lt_succ_iff.mp (e (Fin.last b)).isLt
    have h2 : 2 ^ b * (e (Fin.last b)).val ≤ M * 2 ^ b := by
      rw [Nat.mul_comm M]
      exact Nat.mul_le_mul_left (2 ^ b) hlast
    exact Nat.add_le_add (ih (fun i => e i.castSucc)) h2

/-- **Surjective Interval Coverage of Dyadic Tally Weights (`dyadicTallyWeight_surj_interval`):**
Whenever `1 ≤ M`, adjacent dyadic digit intervals overlap (`M * (2^b - 1) ≥ 2^b - 1`), so every
integer degree `s ∈ [0, M * (2^b - 1)]` is realized by some `e : Fin b → Fin (M + 1)`. -/
theorem dyadicTallyWeight_surj_interval {b M : ℕ} (hM : 1 ≤ M) {s : ℕ}
    (hs : s ≤ M * (2 ^ b - 1)) :
    ∃ e : Fin b → Fin (M + 1), dyadicTallyWeight b (fun i => (e i).val) = s := by
  induction b generalizing s with
  | zero =>
    have hs0 : s = 0 := by
      simpa using hs
    subst hs0
    exact ⟨fun i => Fin.elim0 i, by simp [dyadicTallyWeight]⟩
  | succ b ih =>
    have hpow_pos : 0 < 2 ^ b := Nat.pow_pos (by decide : 0 < 2)
    have hpow1 : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    let d : ℕ := min M (s / 2 ^ b)
    have hd_le_M : d ≤ M := Nat.min_le_left M (s / 2 ^ b)
    have hd_le_div : d ≤ s / 2 ^ b := Nat.min_le_right M (s / 2 ^ b)
    have hmul_le_s : 2 ^ b * d ≤ s := by
      calc 2 ^ b * d
          ≤ 2 ^ b * (s / 2 ^ b) := Nat.mul_le_mul_left (2 ^ b) hd_le_div
        _ ≤ s := Nat.mul_div_le s (2 ^ b)
    have hrem_le : s - 2 ^ b * d ≤ M * (2 ^ b - 1) := by
      by_cases hdiv : s / 2 ^ b ≤ M
      · have hd_eq : d = s / 2 ^ b := Nat.min_eq_right hdiv
        rw [hd_eq]
        have hdm := Nat.div_add_mod s (2 ^ b)
        have hmod_lt : s % 2 ^ b < 2 ^ b := Nat.mod_lt s hpow_pos
        have hrem_mod : s - 2 ^ b * (s / 2 ^ b) ≤ 2 ^ b - 1 := by omega
        calc s - 2 ^ b * (s / 2 ^ b)
            ≤ 1 * (2 ^ b - 1) := by simpa using hrem_mod
          _ ≤ M * (2 ^ b - 1) := Nat.mul_le_mul_right (2 ^ b - 1) hM
      · have hd_eq : d = M := Nat.min_eq_left (by omega)
        rw [hd_eq]
        have hpow_split : 2 ^ (b + 1) - 1 = (2 ^ b - 1) + 2 ^ b := by
          rw [pow_succ']
          omega
        rw [hpow_split, Nat.mul_add, Nat.mul_comm M (2 ^ b)] at hs
        omega
    obtain ⟨e', he'⟩ := ih hrem_le
    let e : Fin (b + 1) → Fin (M + 1) := Fin.snoc e' ⟨d, Nat.lt_succ_of_le hd_le_M⟩
    refine ⟨e, ?_⟩
    rw [dyadicTallyWeight_succ]
    have hinit : (fun i : Fin b => (e i.castSucc).val) = (fun i : Fin b => (e' i).val) := by
      funext i
      simp [e]
    have hlast : (e (Fin.last b)).val = d := by
      simp [e]
    rw [hinit, hlast, he']
    omega

/-- **Exact Dyadic Tally-Weight Image Cardinality (`dyadicTallyWeight_image_card`):**
For `1 ≤ M`, the dyadic monomial substitution `X_i = ξ^(2^i)` collapses the `(M + 1)^b` distinct
multivariate exponent tuples in `Fin b → Fin (M + 1)` onto exactly `M * (2^b - 1) + 1` univariate degrees. -/
theorem dyadicTallyWeight_image_card {b M : ℕ} (hM : 1 ≤ M) :
    ((Finset.univ : Finset (Fin b → Fin (M + 1))).image
      (fun e : Fin b → Fin (M + 1) => dyadicTallyWeight b (fun i => (e i).val))).card =
      M * (2 ^ b - 1) + 1 := by
  have himg :
      (Finset.univ : Finset (Fin b → Fin (M + 1))).image
        (fun e : Fin b → Fin (M + 1) => dyadicTallyWeight b (fun i => (e i).val)) =
      Finset.range (M * (2 ^ b - 1) + 1) := by
    ext s
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun ⟨e, he⟩ => he ▸ dyadicTallyWeight_le b M e, dyadicTallyWeight_surj_interval hM⟩
  rw [himg, Finset.card_range]

/-- **Proposition K.5 Concrete `(b = 8, M = 7)` Dyadic Collapse (`claude_k5_tally_collapse_8_7`):**
At `b = 8` blocks of per-block degree `≤ 7`, the `8^8 = 16,777,216` multivariate exponent tuples
collapse onto `7 * (2^8 - 1) + 1 = 1,786` univariate dyadic degrees (`9,393.7×` collapse). -/
theorem claude_k5_tally_collapse_8_7 :
    Fintype.card (Fin 8 → Fin 8) = 16777216 ∧
    ((Finset.univ : Finset (Fin 8 → Fin 8)).image
      (fun e : Fin 8 → Fin 8 => dyadicTallyWeight 8 (fun i => (e i).val))).card = 1786 := by
  rw [dyadic_digit_box_card 8 7, dyadicTallyWeight_image_card (b := 8) (M := 7) (by decide)]
  decide

private theorem zmod_pow_add_pred_mul {p : ℕ} [Fact (Nat.Prime p)] (x : ZMod p)
    {r : ℕ} (hr : 1 ≤ r) (q : ℕ) :
    x ^ (r + (p - 1) * q) = x ^ r := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  induction q with
  | zero => simp
  | succ q ih =>
    have hstep : r + (p - 1) * (q + 1) = (r + (p - 1) * q - 1) + p := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hbase : (r + (p - 1) * q - 1) + 1 = r + (p - 1) * q := by omega
    rw [hstep, pow_add, ZMod.pow_card, ← pow_succ, hbase, ih]

private def reducedMonomialExp (p : ℕ) (hp : 2 ≤ p) (s : ℕ) : Fin p :=
  if s = 0 then
    ⟨0, by omega⟩
  else
    ⟨(s - 1) % (p - 1) + 1, by
      have hlt : (s - 1) % (p - 1) < p - 1 := Nat.mod_lt (s - 1) (by omega)
      omega⟩

private theorem zmod_pow_eq_reducedMonomialExp {p : ℕ} [Fact (Nat.Prime p)] (s : ℕ) (x : ZMod p) :
    x ^ s = x ^ (reducedMonomialExp p (Fact.out : Nat.Prime p).two_le s).val := by
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  by_cases hs0 : s = 0
  · subst hs0
    simp [reducedMonomialExp]
  · simp only [reducedMonomialExp, hs0, ↓reduceIte]
    let r : ℕ := (s - 1) % (p - 1) + 1
    let q : ℕ := (s - 1) / (p - 1)
    have hr1 : 1 ≤ r := by dsimp [r]; omega
    have hdecomp : s = r + (p - 1) * q := by
      dsimp [r, q]
      have hdm := Nat.div_add_mod (s - 1) (p - 1)
      omega
    conv_lhs => rw [hdecomp]
    exact zmod_pow_add_pred_mul x hr1 q

/-- **Prime-Field Monomial Function Collapse Upper Bound (`claude_k6_prime_field_monomial_card_le`):**
Over any prime finite field `ZMod p` (`[Fact (Nat.Prime p)]`), Fermat reduction `x^p = x` collapses
all monomial evaluation maps `{x ↦ x^s | s ∈ Fin N}` onto at most `p` distinct functions `ZMod p → ZMod p`. -/
theorem claude_k6_prime_field_monomial_card_le (p N : ℕ) [Fact (Nat.Prime p)] :
    ((Finset.univ : Finset (Fin N)).image
      (fun s : Fin N => (fun x : ZMod p => x ^ s.val))).card ≤ p := by
  have hsub :
      ((Finset.univ : Finset (Fin N)).image
        (fun s : Fin N => (fun x : ZMod p => x ^ s.val))) ⊆
      ((Finset.univ : Finset (Fin p)).image
        (fun r : Fin p => (fun x : ZMod p => x ^ r.val))) := by
    intro f hf
    rw [Finset.mem_image] at hf ⊢
    obtain ⟨s, _, rfl⟩ := hf
    refine ⟨reducedMonomialExp p (Fact.out : Nat.Prime p).two_le s.val, Finset.mem_univ _, ?_⟩
    funext x
    exact (zmod_pow_eq_reducedMonomialExp s.val x).symm
  calc ((Finset.univ : Finset (Fin N)).image
          (fun s : Fin N => (fun x : ZMod p => x ^ s.val))).card
      ≤ ((Finset.univ : Finset (Fin p)).image
          (fun r : Fin p => (fun x : ZMod p => x ^ r.val))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin p)).card := Finset.card_image_le
    _ = p := by simp

private theorem zmod17_probe03_injective :
    Function.Injective (fun r : Fin 17 => ((0 : ZMod 17) ^ r.val, (3 : ZMod 17) ^ r.val)) := by
  decide

/-- **Theorem K.6 Finite-Field `ZMod 17` Monomial Function Collapse (`claude_k6_zmod17_monomial_collapse`):**
Over `ZMod 17`, the `1,786` dyadic univariate degrees `0 .. 1785` collapse further under `x^17 = x`
onto **exactly `17`** distinct polynomial evaluation maps `ZMod 17 → ZMod 17`. -/
theorem claude_k6_zmod17_monomial_collapse :
    ((Finset.univ : Finset (Fin 1786)).image
      (fun s : Fin 1786 => (fun x : ZMod 17 => x ^ s.val))).card = 17 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hle :
      ((Finset.univ : Finset (Fin 1786)).image
        (fun s : Fin 1786 => (fun x : ZMod 17 => x ^ s.val))).card ≤ 17 :=
    claude_k6_prime_field_monomial_card_le 17 1786
  have hinj17 : Function.Injective (fun r : Fin 17 => (fun x : ZMod 17 => x ^ r.val)) := by
    intro r₁ r₂ hfun
    apply zmod17_probe03_injective
    exact Prod.ext (congrFun hfun 0) (congrFun hfun 3)
  have hsub17 :
      ((Finset.univ : Finset (Fin 17)).image
        (fun r : Fin 17 => (fun x : ZMod 17 => x ^ r.val))) ⊆
      ((Finset.univ : Finset (Fin 1786)).image
        (fun s : Fin 1786 => (fun x : ZMod 17 => x ^ s.val))) := by
    intro f hf
    rw [Finset.mem_image] at hf ⊢
    obtain ⟨r, _, rfl⟩ := hf
    exact ⟨⟨r.val, by omega⟩, Finset.mem_univ _, rfl⟩
  have hge :
      17 ≤ ((Finset.univ : Finset (Fin 1786)).image
        (fun s : Fin 1786 => (fun x : ZMod 17 => x ^ s.val))).card := by
    calc 17 = (Finset.univ : Finset (Fin 17)).card := by simp
      _ = ((Finset.univ : Finset (Fin 17)).image
            (fun r : Fin 17 => (fun x : ZMod 17 => x ^ r.val))).card :=
            (Finset.card_image_of_injective _ hinj17).symm
      _ ≤ ((Finset.univ : Finset (Fin 1786)).image
            (fun s : Fin 1786 => (fun x : ZMod 17 => x ^ s.val))).card :=
            Finset.card_le_card hsub17
  exact le_antisymm hle hge

/-- **Composed `r`-Copy Tally Perturbation Identity (`claude_composed_tally_diff_pow`):**
For `r > 0` composed copies over any `CommRing R`, the unperturbed quadratic dyadic relation
`(ξ^2 - ξ^2)^r` vanishes identically while shifting `X_1 = ξ^2 + δ` yields `(-δ)^r`. -/
theorem claude_composed_tally_diff_pow {R : Type*} [CommRing R] (ξ δ : R)
    {r : ℕ} (hr : 0 < r) :
    (ξ ^ 2 - ξ ^ 2) ^ r = 0 ∧ (ξ ^ 2 - (ξ ^ 2 + δ)) ^ r = (-δ) ^ r := by
  refine ⟨?_, ?_⟩
  · rw [sub_self, zero_pow (Nat.ne_of_gt hr)]
  · congr 1
    ring

end TallyOwnerDyadicMonomialCollapse

/-! ## Part 10: Finite-Support 187-Node K.1 Tally Split & Step-Bounded Simplex Aliasing -/

section FiniteSupportK1AndStepSimplex

/-- Canonical two-bit K.1 high-degree bill name `cons one one` with `.path = [true, false]`. -/
def k1HighName : Tree := .cons one one

def k1UseHigh : Fm := .mul (.quote k1HighName)
def k1OtherBranch : Fm := .cons (.theta (.quote .nil)) k1UseHigh
def k1BranchProgram : Fm := .ite .guess positiveBranch k1OtherBranch
def k1BranchData : Tree := .cons (.cons one (num 4)) k1BranchProgram.code.tl

def k1BranchRun (negative : Bool) (w : ℤ) (steps : ℕ) : Run ℤ :=
  if negative then ⟨steps, w, [[true, false]], one⟩ else ⟨steps, 1, [[false], [false]], one⟩

/-- Strictly finite-support environment `θ` supported solely on the empty path `[]`. -/
def k1FiniteTheta : List Bool → ℤ :=
  fun p => if p = [] then -1 else 0

/-- Strictly finite-support K.1 bill valuation supported solely on `{[false], [true, false]}`. -/
def k1FiniteBillVal {R : Type*} [CommRing R] (v₀ v₁ : R) : List Bool → R :=
  fun p => if p = [false] then v₀ else if p = [true, false] then v₁ else 0

/-- Formal bivariate K.1 bill valuation mapping `[false] ↦ X₀`, `[true, false] ↦ X₁`, and all other paths to `0`. -/
noncomputable def k1FiniteMvBill : List Bool → MvPolynomial (Fin 2) ℤ :=
  k1FiniteBillVal (MvPolynomial.X 0) (MvPolynomial.X 1)

/-- Evaluate a single integer-weighted `Run ℤ` under any `CommRing R`-valued bill valuation `v`. -/
def evalIntRunBill {R : Type*} [CommRing R] (v : List Bool → R) (r : Run ℤ) : R :=
  (r.th : R) * (r.bill.map v).prod

/-- Sum billed run values across an accepting run list in any `CommRing R`. -/
def evalIntRuns {R : Type*} [CommRing R] (v : List Bool → R) (runs : List (Run ℤ)) : R :=
  (runs.map (evalIntRunBill v)).sum

private theorem k1_187node_derivations :
    StrictEv k1FiniteTheta outer k1BranchData [] ∧
    Ev k1FiniteTheta outer k1BranchData
      [k1BranchRun true (-1) 10, k1BranchRun false (-1) 10] := by
  have hreaders : Fm.ofTree k1BranchData = k1BranchProgram ∧ strictOfTree k1BranchData = .fail := by
    constructor <;> simp [Fm.ofTree, strictOfTree, unary?, k1BranchData, k1BranchProgram,
      positiveBranch, k1OtherBranch, useLow, k1UseHigh, k1HighName, lowName, Fm.code,
      Tree.len, Tree.hd, Tree.tl, Tree.num, Tree.one]
  have hst : StrictEv k1FiniteTheta outer k1BranchData [] := by
    exact StrictEv.run (θ := k1FiniteTheta) (L := fun _ _ => [])
      (StrictEv.id k1BranchData) (StrictEv.quote .nil k1BranchData) (by
        intro r hr s hs
        simp only [List.mem_singleton] at hr hs
        subst r; subst s
        change StrictEv _ (strictOfTree k1BranchData) .nil []
        rw [hreaders.2]
        exact StrictEv.fail _)
  have hpos : Ev k1FiniteTheta positiveBranch .nil [k1BranchRun false (-1) 5] :=
    Ev.cons (Ev.mul (Ev.quote lowName .nil)) (Ev.mul (Ev.quote lowName .nil))
  have hoth : Ev k1FiniteTheta k1OtherBranch .nil [k1BranchRun true (-1) 5] := by
    have h0 := Ev.cons (Ev.theta (θ := k1FiniteTheta) (Ev.quote .nil .nil))
      (Ev.mul (Ev.quote k1HighName .nil))
    simpa [k1OtherBranch, k1UseHigh, k1HighName, k1FiniteTheta, Run.seq, Run.tick, Run.det,
      k1BranchRun, Tree.path, one] using h0
  have hboth : Ev k1FiniteTheta k1BranchProgram .nil
      [k1BranchRun true (-1) 7, k1BranchRun false (-1) 7] := by
    have h0 := Ev.ite (θ := k1FiniteTheta)
      (L := fun r => [k1BranchRun (decide (r.out = .nil)) (-1) 5])
      (Ev.guess .nil)
      (by intro r _ hr; simpa [hr] using hpos)
      (by intro r _ hr; simpa [hr] using hoth)
    simpa [k1BranchProgram, k1BranchRun, Run.seq, Run.tick, Run.det, one] using h0
  have hrel : Ev k1FiniteTheta outer k1BranchData
      [k1BranchRun true (-1) 10, k1BranchRun false (-1) 10] := by
    have h0 := Ev.run (θ := k1FiniteTheta)
      (L := fun _ _ => [k1BranchRun true (-1) 7, k1BranchRun false (-1) 7])
      (Ev.id k1BranchData) (Ev.quote .nil k1BranchData) (by
        intro r hr s hs
        simp only [List.mem_singleton] at hr hs
        subst r; subst s
        change Ev _ (Fm.ofTree k1BranchData) .nil _
        rw [hreaders.1]
        exact hboth)
    simpa [outer, Run.seq, Run.tick, Run.det, k1BranchRun] using h0
  exact ⟨hst, hrel⟩

/-- **Finite-Support 187-Node K.1 Named-Tally Split (`claude_187node_k1_finite_support_split`):**
On the canonical outer program `outer` and 187-node input `k1BranchData` under strictly
finite-support K.1 valuations (`k1FiniteTheta` supported only on `[]`, and `k1FiniteBillVal`
supported only on `[false]` and `[true, false]`, mapping all non-listed paths to `0`),
`StrictEv` halts with `[]` while `Ev` produces two cost-`10` runs whose billed polynomial
evaluates to `v₀^2 - v₁` (and `-h` at `(v₀, v₁) = (x, x^2 + h)`). -/
theorem claude_187node_k1_finite_support_split (x h : ℤ) :
    (Tree.cons outer.code k1BranchData).size = 187 ∧
    Fm.ofTree outer.code = outer ∧
    strictOfTree outer.code = outer ∧
    (∀ p : List Bool, p ≠ [] → k1FiniteTheta p = 0) ∧
    (∀ (v₀ v₁ : ℤ) (p : List Bool), p ≠ [false] → p ≠ [true, false] →
      k1FiniteBillVal v₀ v₁ p = 0) ∧
    StrictEv k1FiniteTheta outer k1BranchData [] ∧
    ∃ runs : List (Run ℤ),
      Ev k1FiniteTheta outer k1BranchData runs ∧
      runs.length = 2 ∧
      (∀ r ∈ runs, r.cost = 10) ∧
      (∀ v₀ v₁ : ℤ, evalIntRuns (k1FiniteBillVal v₀ v₁) runs = v₀ ^ 2 - v₁) ∧
      evalIntRuns (k1FiniteBillVal x (x ^ 2 + h)) runs = -h := by
  obtain ⟨hst, hrel⟩ := k1_187node_derivations
  refine ⟨rfl, outer_canonical_both_decoders.1, outer_canonical_both_decoders.2, ?_, ?_, hst,
    [k1BranchRun true (-1) 10, k1BranchRun false (-1) 10], hrel, rfl, ?_, ?_, ?_⟩
  · intro p hp
    simp [k1FiniteTheta, hp]
  · intro v₀ v₁ p hp0 hp1
    simp [k1FiniteBillVal, hp0, hp1]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  · intro v₀ v₁
    simp [evalIntRuns, evalIntRunBill, k1BranchRun, k1FiniteBillVal]
    ring
  · simp [evalIntRuns, evalIntRunBill, k1BranchRun, k1FiniteBillVal]
    ring

/-- **Tied-Dyadic Aliasing Masks the 187-Node K.1 Run-Split (`claude_187node_k1_dyadic_aliasing_masks_run_split`):**
On the 187-node K.1 witness `(outer, k1BranchData)`, `StrictEv` accepts `0` runs (formal tally
polynomial `0`) whereas `Ev` accepts `2` runs with nonzero multivariate tally polynomial
`X₀^2 - X₁ ≠ 0` in `MvPolynomial (Fin 2) ℤ`; yet along the tied dyadic curve
`v [true, false] = (v [false])^2`, both evaluators collapse identically to `0`. -/
theorem claude_187node_k1_dyadic_aliasing_masks_run_split {R : Type*} [CommRing R] (ξ : R) :
    ∃ l_st l_ev : List (Run ℤ),
      StrictEv k1FiniteTheta outer k1BranchData l_st ∧
      Ev k1FiniteTheta outer k1BranchData l_ev ∧
      l_st.length = 0 ∧
      l_ev.length = 2 ∧
      evalIntRuns k1FiniteMvBill l_st = 0 ∧
      evalIntRuns k1FiniteMvBill l_ev =
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ 2 - MvPolynomial.X (1 : Fin 2) ∧
      ((MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ^ 2 -
        MvPolynomial.X (1 : Fin 2)) ≠ 0 ∧
      (let v := k1FiniteBillVal ξ (ξ ^ 2);
       v [true, false] = (v [false]) ^ 2 ∧
       evalIntRuns v l_st = 0 ∧
       evalIntRuns v l_ev = 0) := by
  obtain ⟨hst, hrel⟩ := k1_187node_derivations
  refine ⟨[], [k1BranchRun true (-1) 10, k1BranchRun false (-1) 10], hst, hrel,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [evalIntRuns, evalIntRunBill, k1BranchRun, k1FiniteMvBill, k1FiniteBillVal]
    ring
  · intro hzero
    have hev := congrArg
      (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (0 : ℤ) else 1)) hzero
    simp at hev
  · dsimp only
    refine ⟨by simp [k1FiniteBillVal], rfl, ?_⟩
    simp [evalIntRuns, evalIntRunBill, k1BranchRun, k1FiniteBillVal]
    ring

end FiniteSupportK1AndStepSimplex

/-! ## Part 11: `.run`-Free Probe Operational Equivalence & Impossibility of a Shared Automaton -/

section ProbeOperationalAndNoSharedAutomaton

private theorem unary?_num (k : ℕ) : unary? (num k) = some k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [num, unary?, ih]

private theorem canonical_code_both_decoders (f : Fm) :
    Fm.ofTree f.code = f ∧ strictOfTree f.code = f := by
  induction f with
  | quote c => simp [Fm.code, Fm.ofTree, strictOfTree, unary?, Tree.len, num]
  | id => simp [Fm.code, Fm.ofTree, strictOfTree, unary?_num, Tree.len_num]
  | hd a ih => simp [Fm.code, Fm.ofTree, strictOfTree, unary?_num, Tree.len_num, ih.1, ih.2]
  | tl a ih => simp [Fm.code, Fm.ofTree, strictOfTree, unary?_num, Tree.len_num, ih.1, ih.2]
  | cons a b iha ihb =>
    simp [Fm.code, Fm.ofTree, strictOfTree, unary?_num, Tree.len_num, Tree.hd, Tree.tl,
      iha.1, iha.2, ihb.1, ihb.2]
  | ite a b c iha ihb ihc =>
    simp [Fm.code, Fm.ofTree, strictOfTree, unary?_num, Tree.len_num, Tree.hd, Tree.tl,
      iha.1, iha.2, ihb.1, ihb.2, ihc.1, ihc.2]
  | run a b iha ihb =>
    simp [Fm.code, Fm.ofTree, strictOfTree, unary?_num, Tree.len_num, Tree.hd, Tree.tl,
      iha.1, iha.2, ihb.1, ihb.2]
  | guess => simp [Fm.code, Fm.ofTree, strictOfTree, unary?_num, Tree.len_num]
  | fail => simp [Fm.code, Fm.ofTree, strictOfTree, unary?_num, Tree.len_num]
  | theta a ih => simp [Fm.code, Fm.ofTree, strictOfTree, unary?_num, Tree.len_num, ih.1, ih.2]
  | mul a ih => simp [Fm.code, Fm.ofTree, strictOfTree, unary?_num, Tree.len_num, ih.1, ih.2]

private def navTree : TreeProbe → Tree → Tree
  | [], t => t
  | .hd :: ps, t => navTree ps t.hd
  | .tl :: ps, t => navTree ps t.tl

private theorem evalProbe_eq_isNilTree_navTree (p : TreeProbe) (t : Tree) :
    evalProbe p t = isNilTree (navTree p t) := by
  induction p generalizing t with
  | nil => rfl
  | cons step ps ih =>
    cases step <;> exact ih _

private theorem isNilTree_eq_true_iff (s : Tree) :
    isNilTree s = true ↔ s = .nil := by
  cases s <;> simp [isNilTree]

private theorem ev_and_strictEv_probeNavFm {A : Type} [CommRing A]
    (θ : List Bool → A) (p : TreeProbe) :
    ∀ (acc : Fm) (x cur : Tree) (k : ℕ),
      Ev θ acc x [Run.det k cur] →
      StrictEv θ acc x [Run.det k cur] →
      Ev θ (probeNavFm acc p) x [Run.det (k + p.length) (navTree p cur)] ∧
      StrictEv θ (probeNavFm acc p) x [Run.det (k + p.length) (navTree p cur)] := by
  induction p with
  | nil =>
    intro acc x cur k hev hst
    simpa [probeNavFm, navTree] using And.intro hev hst
  | cons step ps ih =>
    intro acc x cur k hev hst
    cases step with
    | hd =>
      have hev' : Ev θ (.hd acc) x [Run.det (k + 1) cur.hd] := by
        simpa [Run.tick, Run.det] using Ev.hd hev
      have hst' : StrictEv θ (.hd acc) x [Run.det (k + 1) cur.hd] := by
        simpa [Run.tick, Run.det] using StrictEv.hd hst
      obtain ⟨he_res, hs_res⟩ := ih (.hd acc) x cur.hd (k + 1) hev' hst'
      have hcost : (k + 1) + ps.length = k + (List.cons ProbeStep.hd ps).length := by
        simp [List.length_cons]
        omega
      rw [hcost] at he_res hs_res
      exact ⟨he_res, hs_res⟩
    | tl =>
      have hev' : Ev θ (.tl acc) x [Run.det (k + 1) cur.tl] := by
        simpa [Run.tick, Run.det] using Ev.tl hev
      have hst' : StrictEv θ (.tl acc) x [Run.det (k + 1) cur.tl] := by
        simpa [Run.tick, Run.det] using StrictEv.tl hst
      obtain ⟨he_res, hs_res⟩ := ih (.tl acc) x cur.tl (k + 1) hev' hst'
      have hcost : (k + 1) + ps.length = k + (List.cons ProbeStep.tl ps).length := by
        simp [List.length_cons]
        omega
      rw [hcost] at he_res hs_res
      exact ⟨he_res, hs_res⟩

/-- **Exact Operational Equivalence of `.run`-Free Tree Probes Under `Ev` and `StrictEv`
(`ev_and_strictEv_probeToFm_exact`):**
For every `CommRing A`, ground environment `θ : List Bool → A`, read-only `p : TreeProbe`, and
input `t : Tree`, the `.run`-free formula `probeToFm p` decodes identically from `(probeToFm p).code`
under both `Fm.ofTree` and `strictOfTree`, and both `Ev` and `StrictEv` evaluate `probeToFm p` on `t`
in exact deterministic step cost `p.length + 3` to `(if evalProbe p t then Tree.one else Tree.nil)`. -/
theorem ev_and_strictEv_probeToFm_exact {A : Type} [CommRing A]
    (θ : List Bool → A) (p : TreeProbe) (t : Tree) :
    Fm.ofTree (probeToFm p).code = probeToFm p ∧
    strictOfTree (probeToFm p).code = probeToFm p ∧
    Ev θ (probeToFm p) t
      [Run.det (p.length + 3) (if evalProbe p t then Tree.one else .nil)] ∧
    StrictEv θ (probeToFm p) t
      [Run.det (p.length + 3) (if evalProbe p t then Tree.one else .nil)] := by
  have hcode := canonical_code_both_decoders (probeToFm p)
  obtain ⟨hnav_ev, hnav_st⟩ :=
    ev_and_strictEv_probeNavFm θ p .id t t 1 (Ev.id t) (StrictEv.id t)
  refine ⟨hcode.1, hcode.2, ?_, ?_⟩
  · by_cases hnil : navTree p t = .nil
    · have hprobe : evalProbe p t = true := by
        rw [evalProbe_eq_isNilTree_navTree, isNilTree_eq_true_iff]
        exact hnil
      have hite := Ev.ite (θ := θ) (a := probeNavFm .id p)
        (b := .quote .nil) (c := .quote Tree.one) (x := t)
        (L := fun _ => [Run.det 1 Tree.one])
        hnav_ev
        (by
          intro r hr hne
          simp only [List.mem_singleton] at hr
          subst hr
          exact False.elim (hne hnil))
        (by
          intro r _ _
          exact Ev.quote Tree.one t)
      have hcost : (1 + p.length) + 1 + 1 = p.length + 3 := by omega
      simpa [probeToFm, hprobe, Run.seq, Run.tick, Run.det, hcost] using hite
    · have hprobe : evalProbe p t = false := by
        cases hb : evalProbe p t with
        | false => rfl
        | true =>
          rw [evalProbe_eq_isNilTree_navTree, isNilTree_eq_true_iff] at hb
          exact False.elim (hnil hb)
      have hite := Ev.ite (θ := θ) (a := probeNavFm .id p)
        (b := .quote .nil) (c := .quote Tree.one) (x := t)
        (L := fun _ => [Run.det 1 .nil])
        hnav_ev
        (by
          intro r _ _
          exact Ev.quote .nil t)
        (by
          intro r hr heq
          simp only [List.mem_singleton] at hr
          subst hr
          exact False.elim (hnil heq))
      have hcost : (1 + p.length) + 1 + 1 = p.length + 3 := by omega
      simpa [probeToFm, hprobe, Run.seq, Run.tick, Run.det, hcost] using hite
  · by_cases hnil : navTree p t = .nil
    · have hprobe : evalProbe p t = true := by
        rw [evalProbe_eq_isNilTree_navTree, isNilTree_eq_true_iff]
        exact hnil
      have hite := StrictEv.ite (θ := θ) (a := probeNavFm .id p)
        (b := .quote .nil) (c := .quote Tree.one) (x := t)
        (L := fun _ => [Run.det 1 Tree.one])
        hnav_st
        (by
          intro r hr hne
          simp only [List.mem_singleton] at hr
          subst hr
          exact False.elim (hne hnil))
        (by
          intro r _ _
          exact StrictEv.quote Tree.one t)
      have hcost : (1 + p.length) + 1 + 1 = p.length + 3 := by omega
      simpa [probeToFm, hprobe, Run.seq, Run.tick, Run.det, hcost] using hite
    · have hprobe : evalProbe p t = false := by
        cases hb : evalProbe p t with
        | false => rfl
        | true =>
          rw [evalProbe_eq_isNilTree_navTree, isNilTree_eq_true_iff] at hb
          exact False.elim (hnil hb)
      have hite := StrictEv.ite (θ := θ) (a := probeNavFm .id p)
        (b := .quote .nil) (c := .quote Tree.one) (x := t)
        (L := fun _ => [Run.det 1 .nil])
        hnav_st
        (by
          intro r _ _
          exact StrictEv.quote .nil t)
        (by
          intro r hr heq
          simp only [List.mem_singleton] at hr
          subst hr
          exact False.elim (hnil heq))
      have hcost : (1 + p.length) + 1 + 1 = p.length + 3 := by omega
      simpa [probeToFm, hprobe, Run.seq, Run.tick, Run.det, hcost] using hite

/-- **Impossibility of Any Shared Run-Count, Scalar-Weight, or K.1 Tally Automaton Across `Ev` and
`StrictEv` (`no_shared_automaton_across_evaluators`):**
Combining the 31-node witness `Tree.cons outer.code (payload 0)` (`claude_31node_value_split`,
`1 ≠ 0`) and the 187-node finite-support K.1 witness `Tree.cons outer.code k1BranchData`
(`claude_187node_k1_dyadic_aliasing_masks_run_split`, `2 ≠ 0` runs and `X₀^2 - X₁ ≠ 0`):
1. No single accepting-run-count assignment `W : Tree → ℕ` matches both `Ev` and `StrictEv` on the
   31-node witness (`1 ≠ 0`) or on the 187-node K.1 witness (`2 ≠ 0`);
2. No single scalar weight-sum assignment `V : Tree → ℤ` matches both `Ev` and `StrictEv` on the
   31-node witness; and
3. No single formal K.1 tally-polynomial assignment `P : Tree → MvPolynomial (Fin 2) ℤ` matches both
   `Ev` and `StrictEv` on the 187-node witness (despite tied dyadic evaluations `k1FiniteBillVal ξ (ξ^2)`
   collapsing both to `0`). -/
theorem no_shared_automaton_across_evaluators (θ : List Bool → ℤ) :
    (¬ ∃ W : Tree → ℕ,
      (∀ l : List (Run ℤ), Ev θ outer (payload 0) l →
        W (Tree.cons outer.code (payload 0)) = l.length) ∧
      (∀ l : List (Run ℤ), StrictEv θ outer (payload 0) l →
        W (Tree.cons outer.code (payload 0)) = l.length)) ∧
    (¬ ∃ V : Tree → ℤ,
      (∀ l : List (Run ℤ), Ev θ outer (payload 0) l →
        V (Tree.cons outer.code (payload 0)) = weightSum l) ∧
      (∀ l : List (Run ℤ), StrictEv θ outer (payload 0) l →
        V (Tree.cons outer.code (payload 0)) = weightSum l)) ∧
    (¬ ∃ W : Tree → ℕ,
      (∀ l : List (Run ℤ), Ev k1FiniteTheta outer k1BranchData l →
        W (Tree.cons outer.code k1BranchData) = l.length) ∧
      (∀ l : List (Run ℤ), StrictEv k1FiniteTheta outer k1BranchData l →
        W (Tree.cons outer.code k1BranchData) = l.length)) ∧
    (¬ ∃ P : Tree → MvPolynomial (Fin 2) ℤ,
      (∀ l : List (Run ℤ), Ev k1FiniteTheta outer k1BranchData l →
        P (Tree.cons outer.code k1BranchData) = evalIntRuns k1FiniteMvBill l) ∧
      (∀ l : List (Run ℤ), StrictEv k1FiniteTheta outer k1BranchData l →
        P (Tree.cons outer.code k1BranchData) = evalIntRuns k1FiniteMvBill l)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨W, hEv, hSt⟩
    have h1 : W (Tree.cons outer.code (payload 0)) = 1 := hEv [Run.det 4 .nil] (ev_outer_payload0 θ)
    have h0 : W (Tree.cons outer.code (payload 0)) = 0 := hSt [] (strictEv_outer_payload 0 θ)
    omega
  · rintro ⟨V, hEv, hSt⟩
    obtain ⟨_, _, _, l_ev, l_st, hev, hst, _, _, _, hne⟩ := claude_31node_value_split θ
    exact hne ((hEv l_ev hev).symm.trans (hSt l_st hst))
  · rintro ⟨W, hEv, hSt⟩
    obtain ⟨l_st, l_ev, hst, hev, hlen_st, hlen_ev, _⟩ :=
      claude_187node_k1_dyadic_aliasing_masks_run_split (0 : ℤ)
    have h2 : W (Tree.cons outer.code k1BranchData) = 2 := (hEv l_ev hev).trans hlen_ev
    have h0 : W (Tree.cons outer.code k1BranchData) = 0 := (hSt l_st hst).trans hlen_st
    omega
  · rintro ⟨P, hEv, hSt⟩
    obtain ⟨l_st, l_ev, hst, hev, _, _, hpoly_st, hpoly_ev, hpoly_ne, _⟩ :=
      claude_187node_k1_dyadic_aliasing_masks_run_split (0 : ℤ)
    have heq : evalIntRuns k1FiniteMvBill l_ev = evalIntRuns k1FiniteMvBill l_st :=
      (hEv l_ev hev).symm.trans (hSt l_st hst)
    rw [hpoly_ev, hpoly_st] at heq
    exact hpoly_ne heq

/-- Canonical 27-node outer program `run(quote(payload 0), quote(nil))` embedding the dynamic tag
test internally so its operational outcome is completely independent of the external input tree. -/
def outerFixed29 : Fm := .run (.quote (payload 0)) (.quote .nil)

/-- **29-Node Input-Independent Program Split (`claude_29node_input_independent_split`):**
On the canonical program `outerFixed29 = .run (.quote (payload 0)) (.quote .nil)` (combined pair
size `(Tree.cons outerFixed29.code .nil).size = 29`, decoded identically by `Fm.ofTree` and
`strictOfTree`), for every environment `θ : List Bool → ℤ` and every pair of independent external
arguments `x, y : Tree`, `Ev θ outerFixed29 y` halts in cost `4` with weight sum `1` while
`StrictEv θ outerFixed29 x` halts with `0` runs and weight sum `0`—proving that even arbitrary
program-dependent rewriting of the external argument `x ↦ y` cannot reconcile the two evaluators. -/
theorem claude_29node_input_independent_split :
    (Tree.cons outerFixed29.code .nil).size = 29 ∧
    Fm.ofTree outerFixed29.code = outerFixed29 ∧
    strictOfTree outerFixed29.code = outerFixed29 ∧
    ∀ (θ : List Bool → ℤ) (x y : Tree),
      ∃ l_ev l_st : List (Run ℤ),
        Ev θ outerFixed29 y l_ev ∧
        StrictEv θ outerFixed29 x l_st ∧
        (∀ r ∈ l_ev, r.cost = 4) ∧
        weightSum l_ev = 1 ∧
        weightSum l_st = 0 := by
  have hcode := canonical_code_both_decoders outerFixed29
  refine ⟨by decide, hcode.1, hcode.2, ?_⟩
  intro θ x y
  have hev : Ev θ outerFixed29 y [Run.det 4 .nil] := by
    have h0 := Ev.run (θ := θ) (L := fun _ _ => [Run.det 1 .nil])
      (Ev.quote (payload 0) y) (Ev.quote .nil y) (by
        intro r hr s hs
        simp only [List.mem_singleton] at hr hs
        subst r; subst s
        change Ev θ (Fm.ofTree (payload 0)) .nil [Run.det 1 .nil]
        rw [upstream_tags.1]
        exact Ev.id _)
    simpa [outerFixed29, Run.seq, Run.tick, Run.det] using h0
  have hst : StrictEv θ outerFixed29 x [] := by
    exact StrictEv.run (θ := θ) (L := fun _ _ => [])
      (StrictEv.quote (payload 0) x) (StrictEv.quote .nil x) (by
        intro r hr s hs
        simp only [List.mem_singleton] at hr hs
        subst r; subst s
        change StrictEv θ (strictOfTree (payload 0)) .nil []
        rw [strict_rejects_payload 0]
        exact StrictEv.fail _)
  refine ⟨[Run.det 4 .nil], [], hev, hst, ?_, ?_, ?_⟩
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst r
    rfl
  · simp [weightSum, Run.det]
  · simp [weightSum]

end ProbeOperationalAndNoSharedAutomaton

end PaperProofs.ClaudeRefutation

end
