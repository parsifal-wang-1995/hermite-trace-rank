module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Linarith

/-!
# All real solutions of the affine covariance score near the identity

The model is I + L with L a real vector space of symmetric matrices.
S is the sample and X is the covariance matrix. No positivity assumption
on a candidate solution X occurs in the equations or the bound.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Affine
open Matrix
open scoped Matrix.Norms.Frobenius

abbrev Mat (ι : Type) := Matrix ι ι ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℝ (Mat ι)} {S X : Mat ι}

def Symmetric (L : Submodule ℝ (Mat ι)) : Prop :=
  ∀ A ∈ L, A.IsSymm

def pairing (ι : Type) [Fintype ι] : LinearMap.BilinForm ℝ (Mat ι) where
  toFun X :=
    { toFun := fun Y ↦ trace (X * Y)
      map_add' := fun Y Z ↦ by rw [mul_add,trace_add]
      map_smul' := fun c Y ↦ by simp [mul_smul_comm] }
  map_add' := fun X Y ↦ LinearMap.ext fun Z ↦ by
    simp [add_mul]
  map_smul' := fun c X ↦ LinearMap.ext fun Z ↦ by
    simp [smul_mul_assoc]

def normal (L : Submodule ℝ (Mat ι)) := (pairing ι).orthogonal L

omit [DecidableEq ι] in
theorem mem_normal {A : Mat ι} : A ∈ normal L ↔ ∀ Y ∈ L, trace (Y*A) = 0 := Iff.rfl

theorem trace_square (h : X.IsSymm) : trace (X * X) = ‖X‖^2 := by
  simpa [conjTranspose_eq_transpose_of_trivial,h.eq] using
    (frobenius_norm_sq_eq_trace X).symm

theorem Symmetric.complement (h : Symmetric L) : IsCompl L (normal L) := by
  have hp : (pairing ι).IsRefl := by
    intro X Y he
    change trace (X*Y) = 0 at he
    change trace (Y*X) = 0
    exact (trace_mul_comm Y X).trans he
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hp).mpr
  apply Submodule.disjoint_def.mpr
  intro A ha hb
  have he := mem_normal.mp hb A ha
  rw [trace_square (h A ha)] at he
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp he)

/-- The original rational score equation in every direction of L. -/
structure Score (L : Submodule ℝ (Mat ι)) (S X : Mat ι) : Prop where
  offset : X - 1 ∈ L
  unit : IsUnit X.det
  vanish : ∀ U ∈ L, trace (U * (X⁻¹ * S * X⁻¹ - X⁻¹)) = 0

theorem Score.symmetric (hx : Score L S X) (h : Symmetric L) : X.IsSymm := by
  simpa using (h _ hx.offset).add isSymm_one

theorem Score.identity (hx : Score L S X) :
    trace ((X⁻¹ - 1) * (X⁻¹ - 1)) +
    trace ((X⁻¹ - 1) * ((S-1) + (S-1) * (X⁻¹ - 1))) = 0 := by
  have he := hx.vanish _ hx.offset
  rw [show X⁻¹ * S * X⁻¹ - X⁻¹ = X⁻¹ * (S * X⁻¹ - 1) by noncomm_ring,
      ← mul_assoc,sub_mul,mul_nonsing_inv X hx.unit,one_mul] at he
  rw [← trace_add,show (X⁻¹ - 1) * (X⁻¹ - 1) +
    (X⁻¹ - 1) * (S - 1 + (S - 1) * (X⁻¹ - 1)) =
      - ((1-X⁻¹) * (S * X⁻¹ - 1)) by noncomm_ring,trace_neg,he,neg_zero]

theorem Score.bound (hx : Score L S X) (h : Symmetric L) :
    ‖X⁻¹ - 1‖ ≤ ‖S - 1‖ + ‖S - 1‖ * ‖X⁻¹ - 1‖ := by
  have he := hx.identity
  rw [trace_square ((hx.symmetric h).inv.sub isSymm_one)] at he
  let C := X⁻¹ - 1
  let D := S - 1
  by_cases hz : ‖C‖ = 0
  · change ‖C‖ ≤ ‖D‖ + ‖D‖ * ‖C‖
    simpa only [hz,mul_zero,add_zero] using norm_nonneg D
  have hp := lt_of_le_of_ne (norm_nonneg C) (Ne.symm hz)
  apply le_of_mul_le_mul_left _ hp
  calc
    ‖C‖ * ‖C‖ = ‖trace (C * (D + D * C))‖ := by
      rw [← sq,eq_neg_of_add_eq_zero_left he,Real.norm_eq_abs]
      exact (abs_of_nonpos (by nlinarith [show ‖C‖^2 + trace (C * (D + D*C)) = 0 from he])).symm
    _ ≤ ‖C‖ * ‖D+D*C‖ := norm_trace_mul_le_frobenius_norm _ _
    _ ≤ ‖C‖ * (‖D‖ + ‖D‖ * ‖C‖) := mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add_right (norm_mul_le _ _) _)) hp.le

theorem Score.near (hx : Score L S X) (h : Symmetric L) (hs : ‖S - 1‖ ≤ 1/2) :
    ‖X⁻¹ - 1‖ ≤ 2 * ‖S - 1‖ := by
  nlinarith [hx.bound h,norm_nonneg (X⁻¹-1)]

end DegreeInvariants.Affine
