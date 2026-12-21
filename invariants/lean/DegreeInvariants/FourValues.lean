module

public import DegreeInvariants.BalancedReadings

/-!
# The two possible readings on four different chambers
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Finset Restriction Diagonal Module

variable {E H O : Type} [DecidableEq E] [AddCommGroup H] [Module Bit H]
  [Fintype (Dual Bit (Bit × H))] [CommRing O] {g : Integral O} {z : O}
  {h : E → H} {S : Finset E}

theorem all_small (p : Laws g z) (ι : Bit →+* O) (hi : Function.Injective h)
    (hs : S.Nonempty) (hc : S.card ≤ 4) (hp : ¬Plane h S) :
    observation p (tests ι (lift h)) S = S.card := by
  have hb : Balanced (weight g.toGauge (tests ι (lift h))) S S.card := by
    refine ⟨weight_valid _ _,card_pos.mpr hs,?_,fun _ ↦ ⟨S,Subset.rfl,rfl,?_,le_rfl⟩⟩
    · intro A ha hlt
      exact (not_lt.mpr (card_le_card ha) hlt).elim
    rw [observed_minor,ite_eq_left (not_not.mp (fun e ↦ hp ((four_dependence hi hc).mp e)))]
  rw [p.restricted _ hs,hb.reading,← sq,Real.sqrt_sq (by positivity)]

theorem on_plane (p : Laws g z) (ι : Bit →+* O) (hi : Function.Injective h) (hp : Plane h S) :
    observation p (tests ι (lift h)) S = Real.sqrt 12 := by
  have hc := hp.1
  have hs := card_pos.mp (show 0 < S.card by omega)
  have hb : Balanced (weight g.toGauge (tests ι (lift h))) S 3 := by
    refine ⟨weight_valid _ _,by decide,?_,?_⟩
    · intro A ha hlt
      have e := eq_of_subset_of_card_le ha (by omega)
      rw [e,observed_minor,ite_eq_right ((four_dependence hi hc.le).mpr hp)]
    intro d
    obtain ⟨i,hiS,hm⟩ := S.exists_max_image d hs
    have hA : (S.erase i).card = 3 := by rw [card_erase_of_mem hiS,hc]
    refine ⟨S.erase i,erase_subset _ _,hA,?_,?_⟩
    · have hl : ¬Plane h (S.erase i) := fun e ↦ by have := e.1; omega
      rw [observed_minor,ite_eq_left (not_not.mp
        (fun e ↦ hl ((four_dependence hi (by omega)).mp e)))]
    have hsum := sum_le_sum hm
    rw [sum_const,hc,nsmul_eq_mul] at hsum
    rw [hc]
    norm_num at hsum ⊢
    linarith [sum_erase_add _ d hiS]
  rw [p.restricted _ hs,hb.reading,hc]
  norm_num

theorem reading_four (p : Laws g z) (ι : Bit →+* O) (hi : Function.Injective h) (hc : S.card = 4) :
    (observation p (tests ι (lift h)) S)^2 =
      @ite ℝ (Plane h S) (Classical.propDecidable _) 12 16 := by
  split
  next hP => rw [on_plane p ι hi hP,Real.sq_sqrt (by norm_num)]
  next hP =>
    have hn := card_pos.mp (show 0 < S.card by omega)
    rw [all_small p ι hi hn hc.le hP,hc]
    norm_num

end DegreeInvariants.Chamber
