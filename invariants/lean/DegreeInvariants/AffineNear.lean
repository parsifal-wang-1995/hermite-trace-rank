module

public import DegreeInvariants.AffineChart

/-!
# A neighborhood with exactly one real Gaussian score solution

Global uniqueness among all invertible real matrices in I+L follows
by trapping all of them in the chart provided by the inverse function
theorem. No finiteness or genericity hypothesis on the real fiber is used.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Affine
open Matrix Filter
open scoped Matrix.Norms.Frobenius Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Submodule ℝ (Mat ι)}

theorem coordinate_continuous :
    ContinuousAt (fun p : Mat ι × Mat ι ↦ coordinate p.1 p.2) (1,1) := by
  have hi : ContinuousAt Inv.inv (1 : Mat ι) := by
    apply continuousAt_matrix_inv
    have e : (Ring.inverse : ℝ → ℝ) = Inv.inv := funext Ring.inverse_eq_inv
    rw [det_one,e]
    exact continuousAt_inv₀ one_ne_zero
  have hc : ContinuousAt (fun p : Mat ι × Mat ι ↦ p.2⁻¹) (1,1) :=
    hi.comp (f := Prod.snd) continuousAt_snd
  exact (hc.sub continuousAt_const).add
    (((continuousAt_snd.mul continuousAt_fst).mul continuousAt_snd).sub continuousAt_snd)

theorem coordinate_eventually (h : Symmetric L) {P : Mat ι → Prop}
    (hp : ∀ᶠ z in 𝓝 (0 : Mat ι), P z) :
    ∀ᶠ S in 𝓝 (1 : Mat ι), ∀ X, Score L S X → P (coordinate S X⁻¹) := by
  have ht : ∀ᶠ p : Mat ι × Mat ι in 𝓝 (1,1), P (coordinate p.1 p.2) := by
    apply (coordinate_continuous (ι := ι)).eventually
    simpa [coordinate] using hp
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp ht
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨min (1/2) (ε/2),by positivity,?_⟩
  intro S hs X hx
  apply he (y := (S,X⁻¹))
  rw [Prod.dist_eq,max_lt_iff]
  rw [dist_eq_norm] at hs
  have h₁ := (lt_min_iff.mp hs).1
  have h₂ := (lt_min_iff.mp hs).2
  have h₃ := hx.near h h₁.le
  simp only [dist_eq_norm]
  constructor <;> linarith

theorem eventually_unit (h : Symmetric L) :
    ∀ᶠ z in 𝓝 (0 : Mat ι), IsUnit (covariance h z).det := by
  have hc : Continuous (covariance h) := continuous_const.add (tangent h).continuous
  have hn : (covariance h 0).det ≠ 0 := by simp [covariance]
  exact (hc.matrix_det.continuousAt.tendsto.eventually_ne hn).mono
    fun _ hx ↦ isUnit_iff_ne_zero.mpr hx

theorem eventually_exists (h : Symmetric L) :
    ∀ᶠ S in 𝓝 (1 : Mat ι), ∃ X, Score L S X := by
  have he := (sample_deriv h).map_nhds_eq_of_equiv
  rw [sample_zero] at he
  erw [← he,eventually_map]
  exact (eventually_unit h).mono fun z hz ↦ ⟨_,chart_score h z hz⟩

/-- Every real affine covariance model containing I has an open
neighborhood of I in sample space with exactly one real critical point.
All real invertible candidates are included. -/
theorem unique_real (h : Symmetric L) :
    ∀ᶠ S in 𝓝 (1 : Mat ι), ∃! X, Score L S X := by
  have hl := (sample_deriv h).eventually_left_inverse
  filter_upwards [eventually_exists h,coordinate_eventually h hl] with S hex he
  obtain ⟨X,hX⟩ := hex
  refine ⟨X,hX,fun Y hY ↦ ?_⟩
  have ex := he X hX
  have ey := he Y hY
  rw [hX.backward h] at ex
  rw [hY.backward h] at ey
  rw [← hY.projection h,ey.symm.trans ex,hX.projection h]

end DegreeInvariants.Affine
