module

public import DegreeInvariants.RealBlocks
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Trace.Basic

/-!
# The positive and negative indices of the actual trace form

Use the quadratic form x ↦ Tr(x²). The signature below is the
difference of its two maximal definite subspace dimensions.
Each complex factor contributes +2 and -2 in real coordinates.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.RealBlocks
open Finset Module QuadraticMap

def hermite (A : Type*) [CommRing A] [Algebra ℝ A] : QuadraticForm ℝ A :=
  (Algebra.traceForm ℝ A).toQuadraticMap

theorem hermite_apply {A : Type*} [CommRing A] [Algebra ℝ A] (x : A) :
    hermite A x = Algebra.trace ℝ A (x*x) :=
  Algebra.traceForm_apply ℝ x x

def signature (A : Type*) [CommRing A] [Algebra ℝ A] : ℤ :=
  (sigPos (hermite A) : ℤ) - (sigNeg (hermite A) : ℤ)

theorem trace_pi {J F : Type*} [Fintype J] [Field F] [Algebra ℝ F] [FiniteDimensional ℝ F]
    (x : J → F) : Algebra.trace ℝ (J → F) x = ∑ i, Algebra.trace ℝ F (x i) := by
  classical
  let a := LinearMap.single ℝ (fun _ : J ↦ F)
  let b (j : J) := (LinearMap.proj (R := ℝ) (φ := fun _ : J ↦ F) j).comp
    (Algebra.lmul ℝ (J → F) x)
  have hm : Algebra.lmul ℝ (J → F) x = ∑ j, (a j).comp (b j) := by
    apply LinearMap.ext
    intro y
    rw [LinearMap.sum_apply]
    exact (LinearMap.sum_single_apply (fun _ : J ↦ F) (x*y)).symm
  rw [Algebra.trace_apply,hm,map_sum]
  apply sum_congr rfl
  intro j _
  have e : (b j).comp (a j) = Algebra.lmul ℝ F (x j) := by
    ext y
    change x j * (Pi.single j y : J → F) j = x j * y
    rw [Pi.single_eq_same]
  rw [LinearMap.trace_comp_comm',e,Algebra.trace_apply]

variable {J L : Type}

def axes (J L : Type) : Blocks J L ≃ₗ[ℝ] (J ⊕ L ⊕ L → ℝ) where
  toFun x := Sum.elim x.1 (Sum.elim (fun i ↦ (x.2 i).re) (fun i ↦ (x.2 i).im))
  invFun y := (fun i ↦ y (.inl i), fun i ↦ ⟨y (.inr (.inl i)),y (.inr (.inr i))⟩)
  left_inv x := rfl
  right_inv x := by funext i; rcases i with _|(_|_) <;> rfl
  map_add' x y := by funext i; rcases i with _|(_|_) <;> rfl
  map_smul' c x := by funext i; rcases i with _|(_|_) <;> simp

theorem axes_apply (x : Blocks J L) (i) : axes J L x i =
    Sum.elim x.1 (Sum.elim (fun j ↦ (x.2 j).re) (fun j ↦ (x.2 j).im)) i := rfl

def weights (J L : Type) : J ⊕ L ⊕ L → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 2) (fun _ ↦ -2))

variable [Fintype J] [Fintype L]

theorem diagonal (x : Blocks J L) :
    weightedSumSquares ℝ (weights J L) (axes J L x) = hermite (Blocks J L) x := by
  rw [hermite_apply,Algebra.trace_prod_apply,trace_pi,trace_pi,
    weightedSumSquares_apply,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [axes_apply,weights,Sum.elim_inl,
    Sum.elim_inr,smul_eq_mul,one_mul,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,
    Algebra.trace_self_apply,Algebra.trace_complex_apply,Complex.mul_re]
  congr 1
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem inertia {A : Type*} [CommRing A] [Algebra ℝ A] (e : A ≃ₐ[ℝ] Blocks J L) :
    sigPos (hermite A) = Fintype.card J + Fintype.card L ∧
    sigNeg (hermite A) = Fintype.card L := by
  have he : Equivalent (hermite A) (weightedSumSquares ℝ (weights J L)) := by
    refine ⟨⟨e.toLinearEquiv.trans (axes J L),?_⟩⟩
    intro x
    change weightedSumSquares ℝ (weights J L) (axes J L (e x)) = _
    rw [diagonal,hermite_apply,hermite_apply,← map_mul,Algebra.trace_eq_of_algEquiv]
  rw [QuadraticForm.sigPos_of_equiv_weightedSumSquares he,
    QuadraticForm.sigNeg_of_equiv_weightedSumSquares he]
  have count (P : J ⊕ L ⊕ L → Prop) [DecidablePred P] :
      {i | P i}.ncard = ∑ i, if P i then 1 else 0 := by
    rw [← sum_filter, sum_const,smul_eq_mul,mul_one]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  rw [count,count,Fintype.sum_sum_type,Fintype.sum_sum_type,
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  norm_num [weights]

end DegreeInvariants.RealBlocks
