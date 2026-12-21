module

public import DegreeInvariants.MatrixSeparation
public import DegreeInvariants.GlobalPrice
public import DegreeInvariants.GridPartition

/-!
# All the continuous hypotheses for the matrix problem

The only bounds used are the explicit discrete norm and the
single-column determinant bound. No minimizer, derivative, price
formula or separation condition is required as input.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Finset

variable {J : Type} [Fintype J] {M : (J → ℝ) → ℝ} {A x y : J → ℝ}

theorem reciprocal_convex {u v s c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c)
    (hs : 0 < s) (hs' : s < 1) :
    c / ((1-s)*u+s*v) ≤ (1-s)*(c/u)+s*(c/v) := by
  have hp := add_pos (mul_pos (sub_pos.mpr hs') hu) (mul_pos hs hv)
  rw [div_le_iff₀ hp]
  apply (mul_le_mul_iff_left₀ (mul_pos hu hv)).mp
  have eq : ((1-s)*(c/u)+s*(c/v)) * ((1-s)*u+s*v)*(u*v) =
      c*(u*v) + c*s*(1-s)*(u-v)^2 := by
    field_simp
    ring
  rw [eq]
  exact le_add_of_nonneg_right
    (mul_nonneg (mul_pos (mul_pos hc hs) (sub_pos.mpr hs')).le (sq_nonneg _))

theorem strict_descent (env : Envelope M) (ha : pos A) (hx : pos x) (hy : pos y)
    (le : problem M A y < problem M A x) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    problem M A (along x y s) < problem M A x := by
  have hr : (∑ i, A i / along x y s i) ≤
      (1-s)*(∑ i, A i/x i)+s*(∑ i, A i/y i) := by
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ ↦ reciprocal_convex (hx i) (hy i) (ha i) hs hs'
  have h := add_le_add (env.convex hx hy hs hs') hr
  unfold problem at *
  exact h.trans_lt (by nlinarith only [mul_lt_mul_of_pos_left le hs])

variable {O I : Type} [CommRing O] [Fintype I] [Nonempty I] [Nonempty J] [DecidableEq J]
  {g : Integral O} {V : Matrix I J O} {Q : ℝ} {D : ℕ} {z : O} {m : J → ℝ}

theorem geometry (p : Laws g z) (depth : Depth g V (Q^D)) (hq : 1 < Q) (hg : discrete g Q)
    (ha : pos A) : Geometry (problem (quoteMass g V) A) (Q^D) := by
  refine ⟨one_le_pow₀ hq.le,?_,?_,?_⟩
  · intro x y hx hy
    have e : (∑ i, A i/(x ⊓ y) i) + (∑ i, A i/(x ⊔ y) i) =
        (∑ i, A i/x i) + ∑ i, A i/y i := by
      rw [← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rcases le_total (x i) (y i) with h|h
      · simp [h]
      simp [h,add_comm]
    unfold problem
    linarith only [e,matrix_sub p depth hq hg hx hy]
  · intro x y hx hy le s hs hs'
    exact strict_descent (envelope p V) ha hx hy le hs hs'
  intro H x y u w hx _ _ hw sx sy su sw hh hl
  have e : (∑ i, A i/x i) + (∑ i, A i/w i) = (∑ i, A i/y i) + ∑ i, A i/u i := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i ∈ H
    · rw [(hh i hi).1,(hh i hi).2,add_comm]
    rw [(hl i hi).1,(hl i hi).2]
  unfold problem
  linarith only [e,matrix_split depth hq hg hx hw sx sy su sw hh hl]

theorem continuous_inputs (p : Laws g z) (depth : Depth g V (Q^D))
    (hq : 1 < Q) (hg : discrete g Q) (hn : ∀ j, ∃ i, V i j ≠ 0) (hm : pos m) :
    ∃ y, Data g V Q D m y := by
  obtain ⟨u,hu,he⟩ := global_price p hn hm
  have hfee (α) (ha : 0 < α) : pos (fees Q m α) :=
    fun i ↦ mul_pos (mul_pos ha (zero_lt_one.trans hq)) (hm i)
  refine ⟨u,hg,hq,hm,hu,he,fun α ha ↦ geometry p depth hq hg (hfee α ha),?_⟩
  intro α hα
  obtain ⟨y,hy,best,supp⟩ := optimal_box (envelope p V) hq (radius_pos J D).le (hfee α hα)
  refine ⟨y,hy,?_,supp⟩
  intro w hw
  by_cases e : w = y
  · rw [e]
  exact (best w hw e).le

end DegreeInvariants.Grid
