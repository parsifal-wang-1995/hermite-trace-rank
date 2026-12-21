module

public import DegreeInvariants.AffineNear

/-!
# Complexifying a real affine covariance model

A complex matrix belongs to the affine model precisely when the
real and imaginary parts of its offset both belong to L.
Conjugation preserves the rational score equations and the determinant
condition. Its fixed points are exactly the real solutions.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Affine
open Matrix

abbrev ComplexMat (ι : Type) := Matrix ι ι ℂ

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L : Submodule ℝ (Mat ι)} {S X : Mat ι} {Z : ComplexMat ι}

def lift : Mat ι →+* ComplexMat ι := Complex.ofRealHom.mapMatrix
def conjugate : ComplexMat ι →+* ComplexMat ι := (starRingEnd ℂ).mapMatrix

structure ComplexScore (L : Submodule ℝ (Mat ι)) (S : Mat ι) (Z : ComplexMat ι) : Prop where
  real : Z.map Complex.re - 1 ∈ L
  imaginary : Z.map Complex.im ∈ L
  unit : IsUnit Z.det
  vanish : ∀ U ∈ L, trace (lift U * (Z⁻¹ * lift S * Z⁻¹ - Z⁻¹)) = 0

theorem trace_transfer {R T : Type} [Field R] [Field T] (f : R →+* T)
    (A X S : Matrix ι ι R) (hx : IsUnit X.det) :
    f (trace (A * (X⁻¹ * S * X⁻¹ - X⁻¹))) =
    trace (f.mapMatrix A * ((f.mapMatrix X)⁻¹ * f.mapMatrix S * (f.mapMatrix X)⁻¹ -
      (f.mapMatrix X)⁻¹)) := by
  have hi : (f.mapMatrix X)⁻¹ = f.mapMatrix X⁻¹ :=
    inv_eq_left_inv (by rw [← map_mul,nonsing_inv_mul X hx,map_one])
  rw [hi,← map_mul,← map_mul,← map_sub,← map_mul]
  exact AddMonoidHom.map_trace f _

@[simp]
theorem conjugate_lift (X : Mat ι) : conjugate (lift X) = lift X := by
  ext i j
  exact Complex.conj_ofReal _

@[simp]
theorem conjugate_twice (Z : ComplexMat ι) : conjugate (conjugate Z) = Z := by
  ext i j
  exact star_star _

theorem ComplexScore.conj (h : ComplexScore L S Z) : ComplexScore L S (conjugate Z) := by
  have him : (conjugate Z).map Complex.im = -(Z.map Complex.im) := by
    ext i j
    exact Complex.conj_im _
  refine ⟨h.real,him.symm ▸ L.neg_mem h.imaginary,?_,?_⟩
  · unfold conjugate
    rw [← RingHom.map_det]
    exact h.unit.map _
  intro U hU
  have he := trace_transfer (starRingEnd ℂ) (lift U) Z (lift S) h.unit
  rw [h.vanish U hU,map_zero] at he
  change 0 = trace (conjugate (lift U) * ((conjugate Z)⁻¹ * conjugate (lift S) *
    (conjugate Z)⁻¹ - (conjugate Z)⁻¹)) at he
  rwa [conjugate_lift,conjugate_lift,eq_comm] at he

theorem score_lift_iff : ComplexScore L S (lift X) ↔ Score L S X := by
  have hre : (lift X).map Complex.re = X := by ext i j; rfl
  have him : (lift X).map Complex.im = 0 := by ext i j; rfl
  have hdet : (lift X).det = (X.det : ℂ) :=
    (Complex.ofRealHom.map_det X).symm
  constructor
  · intro h
    have hu := h.unit
    rw [hdet,isUnit_iff_ne_zero,Complex.ofReal_ne_zero] at hu
    have hx := isUnit_iff_ne_zero.mpr hu
    refine ⟨hre ▸ h.real,hx,fun U hU ↦ ?_⟩
    apply Complex.ofReal_injective
    exact (trace_transfer Complex.ofRealHom U X S hx).trans
      ((h.vanish U hU).trans Complex.ofReal_zero.symm)
  intro h
  refine ⟨by rw [hre]; exact h.offset,by rw [him]; exact L.zero_mem,?_,fun U hU ↦ ?_⟩
  · rw [hdet,isUnit_iff_ne_zero,Complex.ofReal_ne_zero]
    exact h.unit.ne_zero
  exact (trace_transfer Complex.ofRealHom U X S h.unit).symm.trans
    (by rw [h.vanish U hU,map_zero])

theorem real_of_fixed (h : conjugate Z = Z) : lift (Z.map Complex.re) = Z := by
  ext i j
  apply Complex.ext
  · rfl
  have he : (starRingEnd ℂ) (Z i j) = Z i j := congrFun (congrFun h i) j
  have hs := congrArg Complex.im he
  rw [Complex.conj_im] at hs
  change (0 : ℝ) = (Z i j).im
  linarith

end DegreeInvariants.Affine
