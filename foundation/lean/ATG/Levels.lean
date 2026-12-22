module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Finite sums over levels

Write nonnegative coordinate weights as a sum of nonnegative multiples
of their threshold indicators. All thresholds can be taken in the finite
set of weights. A chosen ordering of ties is unnecessary in this step.
-/

@[expose] public section
noncomputable section

namespace ATG

open Finset

private theorem steps_aux (s : Finset ℝ) (hs : ∀ a ∈ s, 0 ≤ a) :
    ∃ f : ℝ → ℝ, (∀ t ∈ s, 0 ≤ f t) ∧
      ∀ a ∈ s, (∑ t ∈ s, if t ≤ a then f t else 0) = a := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ ↦ 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨f, hf, he⟩ := ih (fun b hb ↦ hs b (mem_insert_of_mem hb))
    have htotal : (∑ t ∈ s, f t) ≤ a := by
      by_cases h : s.Nonempty
      · let b := s.max' h
        have hb : b ∈ s := s.max'_mem h
        have hb' := he b hb
        rw [sum_congr rfl (g := f) (fun t ht ↦ ite_eq_left (le_max' _ t ht))] at hb'
        exact hb'.le.trans (ha b hb).le
      · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
        exact hs _ (mem_insert_self _ _)
    have ha' : a ∉ s := fun h ↦ (ha _ h).false
    let g := fun t ↦ if t = a then a - ∑ u ∈ s, f u else f t
    have hg : ∀ t ∈ s, g t = f t := fun t ht ↦ ite_eq_right (ha t ht).ne
    refine ⟨g, ?_, ?_⟩
    · intro t ht
      rcases mem_insert.mp ht with h | h
      · subst t
        simpa [g] using sub_nonneg.mpr htotal
      · rw [hg t h]
        exact hf t h
    · intro b hb
      rw [sum_insert ha']
      rcases mem_insert.mp hb with h | h
      · subst b
        rw [ite_eq_left le_rfl, sum_congr rfl (g := f)
          (fun t ht ↦ (ite_eq_left (ha t ht).le).trans (hg t ht))]
        simp [g]
      · rw [ite_eq_right (not_le.mpr (ha b h)), zero_add, ← he b h]
        apply sum_congr rfl
        intro t ht
        rw [hg t ht, he b h]

variable {I : Type*} [Fintype I]

def levels (p : I → ℝ) : Finset ℝ := univ.image p

theorem steps (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∃ f : ℝ → ℝ, (∀ t ∈ levels p, 0 ≤ f t) ∧
      ∀ i, (∑ t ∈ levels p, if t ≤ p i then f t else 0) = p i := by
  obtain ⟨f, hf, hh⟩ := steps_aux (levels p) (by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact hp i)
  exact ⟨f, hf, fun i ↦ hh _ (mem_image_of_mem p (mem_univ i))⟩

def gap (p : I → ℝ) (t : ℝ) : ℝ :=
  if h : ∀ i, 0 ≤ p i then (steps p h).choose t else 0

theorem gap_nonneg (p : I → ℝ) (t : ℝ) (ht : t ∈ levels p) : 0 ≤ gap p t := by
  unfold gap
  split
  · rename_i h
    exact (steps p h).choose_spec.1 _ ht
  · exact le_rfl

theorem sum_gap (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (i : I) :
    (∑ t ∈ levels p, if t ≤ p i then gap p t else 0) = p i := by
  simp only [gap, dite_eq_left hp]
  exact (steps p hp).choose_spec.2 i

theorem gap_le (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) {t : ℝ} (ht : t ∈ levels p) :
    gap p t ≤ t := by
  obtain ⟨i, _, rfl⟩ := mem_image.mp ht
  have h : p i ∈ levels p := mem_image_of_mem p (mem_univ i)
  have hh : ∀ x ∈ levels p, 0 ≤ if x ≤ p i then gap p x else 0 := by
    intro x hx
    split
    · exact gap_nonneg _ _ hx
    · exact le_rfl
  simpa only [ite_eq_left le_rfl, sum_gap p hp i] using single_le_sum hh h

theorem levels_nonempty [Nonempty I] (p : I → ℝ) : (levels p).Nonempty :=
  Finset.univ_nonempty.image p

/-- A total order that only refines the comparison of coordinate weights. -/
@[instance_reducible] def increasing (p : I → ℝ) : LinearOrder I :=
  LinearOrder.lift' (fun i ↦ toLex (p i, Fintype.equivFin I i))
    (by
      intro i j h
      exact (Fintype.equivFin I).injective (congrArg (fun x ↦ (ofLex x).2) h))

theorem increasing_mono (p : I → ℝ) : letI := increasing p; Monotone p := by
  intro i j hij
  have hh : toLex (p i, Fintype.equivFin I i) ≤ toLex (p j, Fintype.equivFin I j) := hij
  rcases Prod.Lex.le_iff.mp hh with h|h
  · exact h.le
  · exact h.1.le

end ATG
