module

public import DegreeInvariants.GenericParity
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# A positive sample with one real critical point and full complex count
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Affine
open Matrix Filter
open scoped Matrix.Norms.Frobenius Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Submodule ℝ (Mat ι)}
    {S X : Mat ι}

theorem positive_of_small (hx : X.IsSymm) (hn : ‖X-1‖ < 1) : X.PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hx)
  intro v hv
  have hp : 0 < v ⬝ᵥ v := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i,Finset.mem_univ _,
      mul_self_pos.mpr hi⟩
  have hvv : (vecMulVec v v).IsSymm := transpose_vecMulVec v v
  have hsq := (trace_square hvv).symm
  rw [vecMulVec_mul_vecMulVec,trace_vecMulVec,dotProduct_smul,smul_eq_mul,← sq] at hsq
  have he : ‖vecMulVec v v‖ = v ⬝ᵥ v := by nlinarith [norm_nonneg (vecMulVec v v)]
  have hb := norm_trace_mul_le_frobenius_norm (X - 1) (vecMulVec v v)
  rw [he,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,sub_mulVec,one_mulVec,
      dotProduct_sub,Real.norm_eq_abs] at hb
  have ht := neg_le_abs (v ⬝ᵥ X *ᵥ v - v ⬝ᵥ v)
  rw [star_trivial]
  nlinarith

theorem Score.positive (hx : Score L S X) (h : Symmetric L) (hs : ‖S-1‖ < 1/2) :
    X.PosDef := by
  have hp := positive_of_small (hx.symmetric h).inv (by linarith [hx.near h hs.le])
  simpa only [nonsing_inv_nonsing_inv X hx.unit] using hp.inv

/-- The complex generic count occurs arbitrarily close to the identity
at positive definite samples with a unique real critical point, itself
positive definite. -/
theorem one_positive (h : Symmetric L) {d : ℕ} (hd : GenericCount L d)
    {ε : ℝ} (he : 0 < ε) :
    ∃ S X : Mat ι, S.PosDef ∧ ‖S - 1‖ < ε ∧ Count L S d ∧
      X.PosDef ∧ Score L S X ∧ ∀ Y, Score L S Y → Y = X := by
  have hb : ∀ᶠ S in 𝓝 (1 : Mat ι), ‖S-1‖ < min ε (1/2) := by
    exact Metric.eventually_nhds_iff.mpr ⟨min ε (1/2),by positivity,
      fun _ h' ↦ by rwa [dist_eq_norm] at h'⟩
  obtain ⟨S,hs,⟨hb',X,hx,hu⟩,hc⟩ := generic_near hd (hb.and (unique_real h))
  obtain ⟨hl,hh⟩ := lt_min_iff.mp hb'
  exact ⟨S,X,positive_of_small hs (by linarith),hl,hc,hx.positive h hh,hx,hu⟩

end DegreeInvariants.Affine
