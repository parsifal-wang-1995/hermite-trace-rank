module

public import DegreeInvariants.CornerRank

/-!
# Lifting a kernel vector along a continuous full-row-rank deformation

A rectangular matrix A(0) has a right inverse B. The explicit
adjugate formula below gives a continuous solution of A(t) y(t) = 0
through every prescribed y(0). This uses no selection theorem.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Tropical
open Matrix Filter Topology

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem right_inverse (A : Matrix I J ℝ) (ha : Function.Surjective A.mulVec)
    [DecidableEq I] : ∃ B : Matrix J I ℝ, A * B = 1 := by
  choose f hf using ha
  let B : Matrix J I ℝ := of fun j i ↦ f (Pi.single i 1) j
  refine ⟨B,?_⟩
  ext i k
  rw [Matrix.one_apply]
  have h := congrFun (hf (Pi.single k 1)) i
  rw [Pi.single_apply] at h
  exact h

theorem continuous_kernel {A : ℝ → Matrix I J ℝ} (ha : Continuous A)
    (h₀ : Function.Surjective (A 0).mulVec) {x : J → ℝ} (hx : A 0 *ᵥ x = 0) :
    ∃ y : ℝ → J → ℝ, Continuous y ∧ y 0 = x ∧ (∀ t, A t *ᵥ y t = 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Function.Surjective (A t).mulVec := by
  classical
  obtain ⟨B,hb⟩ := right_inverse _ h₀
  let M (t : ℝ) := A t * B
  have hm : Continuous M := ha.matrix_mul continuous_const
  have he : M 0 = 1 := hb
  let y (t : ℝ) :=
    (M t).det • x - B *ᵥ ((M t).adjugate *ᵥ (A t *ᵥ x))
  refine ⟨y,?_,?_,?_,?_⟩
  · exact (hm.matrix_det.smul continuous_const).sub
      (continuous_const.matrix_mulVec
        (hm.matrix_adjugate.matrix_mulVec (ha.matrix_mulVec continuous_const)))
  · dsimp only [y]
    rw [hx]
    simp [he]
  · intro t
    dsimp only [y]
    rw [mulVec_sub,mulVec_smul,mulVec_mulVec]
    change _ - M t *ᵥ _ = 0
    rw [mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,sub_self]
  · have h : (M 0).det ≠ 0 := by simp [he]
    filter_upwards [hm.matrix_det.continuousAt.eventually_ne h] with t ht
    intro v
    refine ⟨B *ᵥ ((M t)⁻¹ *ᵥ v),?_⟩
    rw [mulVec_mulVec]
    change M t *ᵥ _ = _
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),one_mulVec]

theorem eventually_rows {P : Type} [Fintype P] {A : ℝ → Matrix P P ℝ}
    (ha : Continuous A) (h₀ : LinearIndependent ℝ (A 0).row) :
    ∀ᶠ t in 𝓝 (0:ℝ), LinearIndependent ℝ (A t).row := by
  classical
  simp only [linearIndependent_row_iff_isUnit,Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero] at h₀ ⊢
  exact ha.matrix_det.continuousAt.eventually_ne h₀

end DegreeInvariants.Tropical
