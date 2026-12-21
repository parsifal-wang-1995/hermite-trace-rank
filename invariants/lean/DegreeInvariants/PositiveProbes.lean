module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Relative orientation from positive conductor probes

The input to the first result is the leading residue relation. The second
result recovers its real signs up to simultaneous reversal from a star of
queries. No geometric identification of the trace dual is assumed here.
-/

@[expose] public section
namespace DegreeInvariants.Orientation

def Opposed (x y : ℝ) : Prop := ∃ z : ℝ, 0 < z ∧ x + z*y = 0

theorem probe_iff {x y : ℝ} (hy : y ≠ 0) : Opposed x y ↔ x*y < 0 := by
  constructor
  · rintro ⟨z, hz, he⟩
    have : x = -(z*y) := eq_neg_of_add_eq_zero_left he
    rw [this,neg_mul,mul_assoc,← sq]
    exact neg_lt_zero.mpr (mul_pos hz (sq_pos_of_ne_zero hy))
  · intro h
    refine ⟨-x/y, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hy with hy'|hy'
      · have hx : 0 < x := by
          by_contra! hx
          exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos hx hy'.le)
        exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hx) hy'
      · have hx : x < 0 := by
          by_contra! hx
          exact h.not_ge (mul_nonneg hx hy'.le)
        exact div_pos (neg_pos.mpr hx) hy'
    · rw [div_mul_cancel₀ _ hy, add_neg_cancel]

theorem unique_slope {x y z : ℝ} (hy : y ≠ 0) :
    x + z*y = 0 ↔ z = -x/y := by
  rw [eq_div_iff hy]
  constructor <;> intro h <;> linarith

theorem positive_ref {x y : ℝ} (hx : 0 < x) (hy : y ≠ 0) :
    Opposed x y ↔ ¬ 0 < y := by
  rw [probe_iff hy, mul_neg_iff]
  simp only [hx, not_lt.mpr hx.le, true_and, false_and, or_false]
  exact ⟨fun h ↦ not_lt.mpr h.le, fun h ↦ lt_of_le_of_ne (le_of_not_gt h) hy⟩

theorem negative_ref {x y : ℝ} (hx : x < 0) (hy : y ≠ 0) :
    Opposed x y ↔ 0 < y := by
  simp [probe_iff hy, mul_neg_iff, hx, not_lt.mpr hx.le]

theorem relative_signs {I : Type*} (u v : I → ℝ) (hu : ∀ i, u i ≠ 0)
    (hv : ∀ i, v i ≠ 0) (o : I)
    (same : ∀ i, Opposed (u o) (u i) ↔ Opposed (v o) (v i)) :
    (∀ i, 0 < u i ↔ 0 < v i) ∨ (∀ i, 0 < u i ↔ ¬ 0 < v i) := by
  rcases lt_or_gt_of_ne (hu o) with ho|ho <;>
    rcases lt_or_gt_of_ne (hv o) with hp|hp
  · exact Or.inl fun i ↦ (negative_ref ho (hu i)).symm.trans
      ((same i).trans (negative_ref hp (hv i)))
  · exact Or.inr fun i ↦ (negative_ref ho (hu i)).symm.trans
      ((same i).trans (positive_ref hp (hv i)))
  · right
    intro i
    have h := (positive_ref ho (hu i)).symm.trans ((same i).trans (negative_ref hp (hv i)))
    exact not_not.symm.trans (not_congr h)
  · left
    intro i
    have h := (positive_ref ho (hu i)).symm.trans ((same i).trans (positive_ref hp (hv i)))
    exact not_iff_not.mp h

end DegreeInvariants.Orientation
