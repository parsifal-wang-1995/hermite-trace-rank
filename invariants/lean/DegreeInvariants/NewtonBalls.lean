module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# An approximate inverse gives a unique simple zero

Real or complex coordinates may be viewed as a finite-dimensional
real normed space. No assumption that the proposed inverse is exact
or even invertible is made. The two norm bounds used here are checked
on concrete inputs outside Lean.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.NewtonBalls
open Metric Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem injective_of_bound (A B : E →L[ℝ] E)
    (h : ‖ContinuousLinearMap.id ℝ E - A.comp B‖ ≤ 3/4) :
    Function.Injective (A.comp B) := by
  intro x y he
  have v := (ContinuousLinearMap.id ℝ E - A.comp B).le_opNorm (x-y)
  have u := v.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  change ‖x-y - (A.comp B) (x-y)‖ ≤ 3/4 * ‖x-y‖ at u
  rw [map_sub,he,sub_self,sub_zero] at u
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))

theorem simple_of_bound [FiniteDimensional ℝ E] (A B : E →L[ℝ] E)
    (h : ‖ContinuousLinearMap.id ℝ E - A.comp B‖ ≤ 3/4) :
    Function.Injective A ∧ Function.Bijective B := by
  have hAB := injective_of_bound A B h
  have hB : Function.Injective B := fun _ _ he ↦ hAB (congrArg A he)
  have hs : Function.Surjective B :=
    LinearMap.surjective_of_injective (f := B.toLinearMap) hB
  refine ⟨?_,hB,hs⟩
  intro x y
  obtain ⟨u,rfl⟩ := hs x
  obtain ⟨v,rfl⟩ := hs y
  exact fun he ↦ congrArg B (hAB he)

theorem unique_root [CompleteSpace E] [FiniteDimensional ℝ E]
    (F : E → E) (J : E → E →L[ℝ] E) (Y : E →L[ℝ] E) (c : E) (r : ℝ)
    (hr : 0 ≤ r)
    (deriv : ∀ x ∈ closedBall c r, HasFDerivAt F (J x) x)
    (small : ‖Y (F c)‖ ≤ r/4)
    (bound : ∀ x ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ E - Y.comp (J x)‖ ≤ 3/4) :
    ∃ x ∈ closedBall c r, F x = 0 ∧ Function.Bijective (J x) ∧
      ∀ y ∈ closedBall c r, F y = 0 → y = x := by
  let T (x : E) := x - Y (F x)
  have c_in : c ∈ closedBall c r := mem_closedBall_self hr
  have dT (x : E) (hx : x ∈ closedBall c r) :
      HasFDerivWithinAt T (ContinuousLinearMap.id ℝ E - Y.comp (J x)) (closedBall c r) x :=
    ((hasFDerivAt_id x).sub (Y.hasFDerivAt.comp x (deriv x hx))).hasFDerivWithinAt
  have lip (x y : E) (hx : x ∈ closedBall c r) (hy : y ∈ closedBall c r) :
      dist (T x) (T y) ≤ 3/4 * dist x y := by
    rw [dist_eq_norm_sub,dist_eq_norm_sub]
    exact (convex_closedBall c r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      dT bound hy hx
  have hcc : dist (T c) c ≤ r/4 := by
    rw [dist_eq_norm_sub,show T c - c = -Y (F c) by unfold T; abel,norm_neg]
    exact small
  have hm : MapsTo T (closedBall c r) (closedBall c r) := by
    intro x hx
    rw [mem_closedBall]
    linarith [dist_triangle (T x) (T c) c,lip x c hx c_in,mem_closedBall.mp hx]
  let K : ℝ≥0 := ⟨3/4,by norm_num⟩
  have hc : ContractingWith K (MapsTo.restrict _ _ _ hm) := by
    refine ⟨show (3:ℝ)/4 < 1 by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    exact lip _ _ x.2 y.2
  obtain ⟨x,hx,ht,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hc c_in (edist_ne_top _ _)
  have h := simple_of_bound Y (J x) (bound x hx)
  have hz : Y (F x) = 0 := sub_eq_self.mp (show x-Y (F x) = x from ht)
  refine ⟨x,hx,h.1 (hz.trans (map_zero Y).symm),h.2,?_⟩
  intro y hy he
  have ht' : T y = y := by simp [T,he]
  have u := lip y x hy hx
  rw [ht',show T x = x from ht] at u
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := y) (y := x)])

end DegreeInvariants.NewtonBalls
