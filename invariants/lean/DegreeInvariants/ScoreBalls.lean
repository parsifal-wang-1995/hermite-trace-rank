module

public import DegreeInvariants.NewtonBalls

/-!
# From exact residual tests to a family of distinct simple roots

The constants in covariance and in the sparse twenty-box example.
The finite input inequalities, polynomials and derivative bounds
are supplied separately by the written and integer certificates.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.NewtonBalls
open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {J : E → E →L[ℝ] E} {c : E} {r : ℝ}

structure Check (F : E → E) (J : E → E →L[ℝ] E) (c : E) (r : ℝ) : Prop where
  pos : 0 ≤ r
  derivative : ∀ x ∈ closedBall c r, HasFDerivAt F (J x) x
  test : ∃ Y : E →L[ℝ] E, ‖Y (F c)‖ ≤ r/4 ∧
    ∀ x ∈ closedBall c r, ‖ContinuousLinearMap.id ℝ E - Y.comp (J x)‖ ≤ 3/4

theorem of_residuals (Y : E →L[ℝ] E) {e b f l : ℝ}
    (hr : 0 ≤ r) (deriv : ∀ x ∈ closedBall c r, HasFDerivAt F (J x) x)
    (inverse : ‖Y‖ ≤ b) (residual : ‖F c‖ ≤ f)
    (center : ‖ContinuousLinearMap.id ℝ E - Y.comp (J c)‖ ≤ e)
    (variation : ∀ x ∈ closedBall c r, ‖J x - J c‖ ≤ l*r)
    (small : b*f ≤ r/4) (lip : e+b*(l*r) ≤ 3/4) : Check F J c r := by
  have hb : 0 ≤ b := (norm_nonneg Y).trans inverse
  refine ⟨hr,deriv,Y,?_,?_⟩
  · exact (Y.le_opNorm _).trans ((mul_le_mul inverse residual (norm_nonneg _) hb).trans small)
  intro x hx
  rw [show ContinuousLinearMap.id ℝ E - Y.comp (J x) =
      (ContinuousLinearMap.id ℝ E - Y.comp (J c)) - Y.comp (J x-J c) by
        rw [ContinuousLinearMap.comp_sub]; abel]
  refine (norm_sub_le_of_le center ?_).trans lip
  exact (Y.opNorm_comp_le _).trans (mul_le_mul inverse (variation x hx) (norm_nonneg _) hb)

theorem covariance_check (Y : E →L[ℝ] E)
    (deriv : ∀ x ∈ closedBall c (1/2^88), HasFDerivAt F (J x) x)
    (inverse : ‖Y‖ ≤ 2^35) (residual : ‖F c‖ ≤ 1/2^132)
    (center : ‖ContinuousLinearMap.id ℝ E - Y.comp (J c)‖ ≤ 1/2)
    (variation : ∀ x ∈ closedBall c (1/2^88), ‖J x-J c‖ ≤ 2^38*(1/2^88)) :
    Check F J c (1/2^88) :=
  of_residuals Y (by norm_num) deriv inverse residual center variation (by norm_num) (by norm_num)

theorem sparse_check (Y : E →L[ℝ] E)
    (deriv : ∀ x ∈ closedBall c (1/10^15), HasFDerivAt F (J x) x)
    (inverse : ‖Y‖ ≤ 10^4) (residual : ‖Y (F c)‖ ≤ 1/10^20)
    (center : Y.comp (J c) = ContinuousLinearMap.id ℝ E)
    (variation : ∀ x ∈ closedBall c (1/10^15), ‖J x-J c‖ ≤ 9*10^7*(1/10^15)) :
    Check F J c (1/10^15) := by
  refine ⟨by norm_num,deriv,Y,residual.trans (by norm_num),?_⟩
  intro x hx
  rw [← center,← ContinuousLinearMap.comp_sub]
  apply (Y.opNorm_comp_le _).trans
  rw [norm_sub_rev]
  exact (mul_le_mul inverse (variation x hx) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem distinct_simple_roots [CompleteSpace E] [FiniteDimensional ℝ E]
    {I : Type*} (centers : I → E)
    (valid : ∀ i, Check F J (centers i) r)
    (sep : ∀ i j, i ≠ j → r+r < dist (centers i) (centers j)) :
    ∃ roots : I → E, Function.Injective roots ∧
       ∀ i, roots i ∈ closedBall (centers i) r ∧ F (roots i) = 0 ∧
         Function.Bijective (J (roots i)) ∧
         ∀ y ∈ closedBall (centers i) r, F y = 0 → y = roots i := by
  choose Y hy hm using fun i ↦ (valid i).test
  choose roots hx he hb hu using fun i ↦
    unique_root F J (Y i) _ _ (valid i).pos (valid i).derivative (hy i) (hm i)
  refine ⟨roots,?_,fun i ↦ ⟨hx i,he i,hb i,hu i⟩⟩
  intro i j e
  by_contra h
  apply (sep i j h).not_ge
  apply (dist_triangle _ (roots i) _).trans
  exact add_le_add ((dist_comm _ _).le.trans (mem_closedBall.mp (hx i)))
    (e.symm ▸ mem_closedBall.mp (hx j))

end DegreeInvariants.NewtonBalls
