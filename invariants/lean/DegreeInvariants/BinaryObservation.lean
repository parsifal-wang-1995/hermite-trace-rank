module

public import DegreeInvariants.ActionRecovery
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Binary configurations observed at three sites

Take every linear functional as a row. This redundant presentation makes
the independent minors transparent. Passing to a basis of the dual gives
the usual matrix. The coefficient field embeds as constants in the
valued ring, for example in the formal power series over the binary field.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Module Finset Restriction Diagonal Matrix

abbrev Bit := ZMod 2

theorem dichotomy : ∀ a : Bit, a = 0 ∨ a = 1 := by decide

variable {E H O : Type} [AddCommGroup H] [Module Bit H] [CommRing O]

def tests (ι : Bit →+* O) (v : E → H) : Matrix (Dual Bit H) E O :=
  Matrix.of fun f j ↦ ι (f (v j))

theorem interpolate [Fintype E] [DecidableEq E] {v : E → H}
    (h : LinearIndependent Bit v) :
    ∃ f : E → Dual Bit H, ∀ i j, f i (v j) = if i = j then 1 else 0 := by
  obtain ⟨g,hg⟩ := (Fintype.linearCombination Bit v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp h))
  refine ⟨fun i ↦ (LinearMap.proj i).comp g,fun i j ↦ ?_⟩
  have he : Fintype.linearCombination Bit v (Pi.single j 1) = v j := by
    simp [Fintype.linearCombination_apply,Pi.single_apply]
  have eq : g (v j) = Pi.single j 1 := by
    rw [← he]
    exact DFunLike.congr_fun hg _
  change g (v j) i = _
  simp [eq,Pi.single_apply]

theorem singular [Fintype E] [DecidableEq E] {v : E → H}
    (h : ¬ LinearIndependent Bit v) (f : E → Dual Bit H) :
    (Matrix.of fun i j ↦ f i (v j)).det = 0 := by
  let M : Matrix E E Bit := Matrix.of fun i j ↦ f i (v j)
  obtain ⟨c,hc,j,hj⟩ := Fintype.not_linearIndependent_iff.mp h
  by_contra hdet
  have hu : IsUnit M := (M.isUnit_iff_isUnit_det).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hz : ∑ k, c k • M.col k = 0 := by
    funext i
    have e := congrArg (f i) hc
    simp only [map_sum,map_smul,map_zero] at e
    rw [Finset.sum_apply]
    exact e
  exact hj (Fintype.linearIndependent_iff.mp (linearIndependent_cols_of_isUnit hu) c hz j)

variable [DecidableEq E] [Fintype (Dual Bit H)] {g : Integral O}

theorem observed_minor (ι : Bit →+* O) (v : E → H) (S : Finset E) :
    weight g.toGauge (tests ι v) S =
      @ite ℝ (LinearIndependent Bit (fun i : ↥S ↦ v i.val)) (Classical.propDecidable _) 1 0 := by
  classical
  split
  next h =>
    refine le_antisymm (sup'_le _ _ (fun _ _ ↦ g.le_one _)) ?_
    obtain ⟨f,hf⟩ := interpolate h
    have e : (tests ι v).submatrix f (fun i : ↥S ↦ i.val) = 1 := by
      ext i j
      simp [tests,hf,Matrix.one_apply,apply_ite ι]
    refine le_trans ?_ (le_sup' (minorValue g.toGauge (tests ι v) S) (mem_univ f))
    rw [minorValue,e,det_one,g.one]
  next h =>
    refine le_antisymm (sup'_le _ _ ?_) (weight_nonneg _ _ _)
    intro f _
    let M : Matrix (↥S) (↥S) Bit := Matrix.of fun i j ↦ f i (v j.val)
    have he : M.det = 0 := singular h f
    have e : (tests ι v).submatrix f (fun i : ↥S ↦ i.val) = ι.mapMatrix M := rfl
    rw [minorValue,e,← RingHom.map_det,he,map_zero,g.zero]

theorem measured_independence {z : O} (p : Laws g z) (ι : Bit →+* O)
    (v w : E → H) (k : ℕ) :
    (∀ S, S.Nonempty → S.card ≤ k →
       observation p (tests ι v) S = observation p (tests ι w) S) ↔
    (∀ S : Finset E, S.card ≤ k →
      (LinearIndependent Bit (fun i : ↥S ↦ v i.val) ↔
       LinearIndependent Bit (fun i : ↥S ↦ w i.val))) := by
  classical
  rw [placed_hierarchy]
  apply forall_congr'
  intro S
  apply forall_congr'
  intro _
  rw [observed_minor,observed_minor]
  split <;> split <;> simp_all

end DegreeInvariants.Chamber
