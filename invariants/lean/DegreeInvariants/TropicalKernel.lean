module

public import DegreeInvariants.ActivePairs

/-!
# All tropical points use one common kernel

For small positive t the initial matrices A_p(t) are obtained from
the same coefficient matrix by invertible diagonal changes on the
left and right. This gives the homogeneous-product representation
on an (s - n)-dimensional vector space.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Tropical.Cells
open Matrix Module Finset Filter Topology

variable {I J P V : Type} [AddCommGroup V] [Module ℝ V] (s : Cells I J P V)

def coeff (t : ℝ) : Matrix I J ℝ := of fun i j ↦ t ^ s.h i j

def point (p : P) (t : ℝ) (x : J → ℝ) (j : J) := t ^ (s.A j (s.root p)) * x j

theorem entry (p : P) {t : ℝ} (ht : 0 < t) (x : J → ℝ) (i : I) (j : J) :
    s.initial p t i j * x j =
      (t ^ (-s.minimum p i)) * s.coeff t i j * s.point p t x j := by
  rw [initial,coeff,point,Matrix.of_apply,Matrix.of_apply,gap,sub_eq_add_neg,
    Real.rpow_add ht,Real.rpow_add ht]
  ac_rfl

variable [Fintype J]

theorem rescale (p : P) {t : ℝ} (ht : 0 < t) (x : J → ℝ) (i : I) :
    (s.initial p t *ᵥ x) i = (t ^ (-s.minimum p i)) * (s.coeff t *ᵥ s.point p t x) i := by
  simp only [Matrix.mulVec,dotProduct,s.entry p ht x,mul_assoc,Finset.mul_sum]

theorem common_zero (p : P) {t : ℝ} (ht : 0 < t) (x : J → ℝ) (he : s.initial p t *ᵥ x = 0) :
    s.point p t x ∈ (s.coeff t).mulVecLin.ker := by
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
  funext i
  have h := s.rescale p ht x i
  rw [he,Pi.zero_apply] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Real.rpow_pos_of_pos ht _).ne'

theorem coeff_onto (p : P) {t : ℝ} (ht : 0 < t)
    (h : Function.Surjective (s.initial p t).mulVec) :
    Function.Surjective (s.coeff t).mulVecLin := by
  intro v
  obtain ⟨x,hx⟩ := h fun i ↦ t ^ (-s.minimum p i) * v i
  refine ⟨s.point p t x,?_⟩
  funext i
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos ht (-s.minimum p i)).ne'
  exact (s.rescale p ht x i).symm.trans (congrFun hx i)

variable [Fintype I]

theorem dimension {t : ℝ} (h : Function.Surjective (s.coeff t).mulVecLin) :
    finrank ℝ (s.coeff t).mulVecLin.ker + Fintype.card I = Fintype.card J := by
  have he := (s.coeff t).mulVecLin.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr h,finrank_top,finrank_pi,finrank_pi,add_comm] at he

omit [Fintype J] in
theorem product_row (p : P) {t : ℝ} (ht : 0 < t) (x : J → ℝ) (w : I → J) :
    (∏ i, s.initial p t i (w i) * x (w i)) =
      (∏ i, t ^ (-s.minimum p i)) * (∏ i, s.coeff t i (w i)) * ∏ i, s.point p t x (w i) := by
  simp_rw [s.entry p ht x,prod_mul_distrib]

end DegreeInvariants.Tropical.Cells
