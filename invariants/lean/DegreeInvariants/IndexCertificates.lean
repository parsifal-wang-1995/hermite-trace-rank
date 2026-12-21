module

public import DegreeInvariants.LikelihoodHessian

/-!
# Certifying a Morse count from a finite list of boxes

The predicates in the final counts concern solutions of the eight input
equations. An optional positivity condition tests the five diagonal
entries of the covariance. Negative index is the maximum dimension of
a negative definite subspace of the second variation.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant
open QuadraticMap Finset

structure IndexRow where
  cell : Box
  pattern : I → Bool
  k : ℕ

namespace IndexRow

def allowed (a : IndexRow) (positive : Bool) (k : ℕ) : Bool :=
  decide (a.k = k) && (!positive || decide (∀ i, a.pattern i = true))

def check (s : Input) (d : Plan) (a : IndexRow) : Bool :=
  let Y := a.cell.coordinates d s
  a.cell.bracket d.p && a.cell.divisions d s &&
    decide (∀ i, (Y i).apart = true ∧ (Y i).positive = a.pattern i) &&
    (Box.hessian s Y).check a.k && decide (a.k < 3)

def checkAll {n : ℕ} (s : Input) (d : Plan) (rows : Fin n → IndexRow) : Bool :=
  Box.ordered (fun i ↦ (rows i).cell) && decide (∀ i, check s d (rows i) = true)

def tally {n : ℕ} (rows : Fin n → IndexRow) (positive : Bool) (k : ℕ) :=
  (univ.filter fun i ↦ (rows i).allowed positive k = true).card

end IndexRow

def Input.feasible (s : Input) (X : Raw ℝ) : Prop := ∀ i, 0 < s.yVal X i

noncomputable def Input.morseCount (s : Input) (positive : Bool) (k : ℕ) :=
  Nat.card {X : s.Solutions ℝ // sigNeg (s.hessianForm X.val) = k ∧
    (positive = true → s.feasible X.val)}

structure IndexRow.Describes (s : Input) (a : IndexRow) (X : Raw ℝ) : Prop where
  regular : (s.hessian X).regular
  slope : ∀ v, HasDerivAt (s.objective X v) 0 0
  second : ∀ v, HasDerivAt (deriv (s.objective X v)) (s.hessianForm X v) 0
  index : sigNeg (s.hessianForm X) = a.k
  bound : a.k < 3
  signs : ∀ i, 0 < s.yVal X i ↔ a.pattern i = true

variable {s : Input} {d : Plan} {m n : ℕ} {rows : Fin n → IndexRow} {a : IndexRow}

theorem IndexRow.bracket_ok (ha : check s d a) : a.cell.bracket d.p := by
  simp only [check,Bool.and_eq_true] at ha
  exact ha.1.1.1.1

theorem Certified.describe (h : Certified s d m) (hs : s.Valid ℝ) (hc : Covariance s)
    (ha : IndexRow.check s d a) {X : Raw ℝ} (hx : s.raw X) (hz : a.cell.holds X.project) :
    a.Describes s X := by
  simp only [IndexRow.check,Bool.and_eq_true,decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨_,hd⟩,hp⟩,hb⟩,hk⟩ := ha
  have hY := h.boxes hs hc hx hz hd
  obtain ⟨hreg,hi⟩ := Hessian.checked (Box.hessian_ok s hY) hb
  refine ⟨hreg,fun v ↦ s.stationary v hx hc,fun v ↦ s.second v hx,
    (s.index_eq hreg).trans hi,hk,?_⟩
  intro i
  rw [← (hp i).2,← (hY i).sign (hp i).1,decide_eq_true_eq,hx.reciprocal,inv_pos]

theorem IndexRow.Describes.iff {X : Raw ℝ} (h : a.Describes s X) (p : Bool) (k : ℕ) :
    a.allowed p k = true ↔
      sigNeg (s.hessianForm X) = k ∧ (p = true → s.feasible X) := by
  rw [h.index,Input.feasible]
  simp_rw [h.signs]
  cases p <;> simp [allowed]

theorem IndexRow.exact_counts {f : Fin n ≃ s.Solutions ℝ}
    (h : ∀ i, (rows i).Describes s (f i).val) (p : Bool) (k : ℕ) :
    s.morseCount p k = tally rows p k := by
  let g : {i // (rows i).allowed p k = true} ≃
      {X : s.Solutions ℝ // sigNeg (s.hessianForm X.val) = k ∧
        (p = true → s.feasible X.val)} :=
    f.subtypeEquiv fun i ↦ (h i).iff p k
  rw [Input.morseCount,← Nat.card_congr g,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

theorem Certified.audit [Fact (Nat.Prime m)] (h : Certified s d m) (hs : s.Valid ℝ)
    (hc : Covariance s) (card : Nat.card (s.Solutions ℝ) = n)
    (ok : IndexRow.checkAll s d rows) :
    (∃ f : Fin n ≃ s.Solutions ℝ, ∀ i, (rows i).Describes s (f i).val) ∧
    s.morseCount = IndexRow.tally rows := by
  simp only [IndexRow.checkAll,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨f,hf⟩ := h.enumerate hs card _ ok.1 fun i ↦ IndexRow.bracket_ok (ok.2 i)
  have good (i) := h.describe hs hc (ok.2 i) (f i).property (hf i)
  exact ⟨⟨f,good⟩,funext fun _ ↦ funext fun _ ↦ IndexRow.exact_counts (f := f) good _ _⟩

end DegreeInvariants.Eliminant
