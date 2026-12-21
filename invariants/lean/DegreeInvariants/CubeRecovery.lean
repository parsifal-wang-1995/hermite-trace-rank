module

public import DegreeInvariants.CubeRelations

/-!
# Four-point recovery on the entire projective sign configuration

Compare two *unknown* assignments f, g of a fixed label set to the
projective signs. One integer per set of four different labels determines
every degree of the Hilbert function on every labelled restriction.
The output field may differ from the input field.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Collision
open Finset Matrix
open scoped symmDiff

variable {I E J : Type} [DecidableEq I] (K : Type) [Field K] [CharZero K]

theorem rect_rank (f : E ≃ Finset I) {c : Fin 4 → E} (hc : Function.Injective c) :
    Rect K (f (c 0)) (f (c 1)) (f (c 2)) (f (c 3)) ↔ hilbert K (chart f) c 1 ≠ 4 := by
  have hr := full_iff K (chart f) c 1
  rw [Fintype.card_fin] at hr
  rw [Ne,hr]
  constructor
  · rintro ⟨_,_,_,a,b,_,_,_,ht⟩ h
    let v : Fin 4 → K := ![a+b-1,-a,-b,1]
    have hv := h v ((relation_iff f c v).mpr (by
      constructor
      · change a+b-1 + -a + -b + 1 = 0
        ring
      intro i
      change -a * _ + -b * _ + 1 * _ = 0
      rw [ht i]
      ring)) 3
    exact one_ne_zero hv
  intro h
  push Not at h
  obtain ⟨w,hw,i,hi⟩ := h
  obtain ⟨hz,he⟩ := (relation_iff f c w).mp hw
  have ne (u v : Fin 4) (h : u ≠ v) : f (c u) ≠ f (c v) := f.injective.ne (hc.ne h)
  have nn (u : Fin 4) (h : u ≠ 0) : (f (c 0) ∆ f (c u)).Nonempty :=
    ne_empty_iff_nonempty.mp fun e ↦ ne _ _ h.symm (Finset.symmDiff_eq_empty.mp e)
  have dj (u v : Fin 4) (h : u ≠ v) :
      f (c 0) ∆ f (c u) ≠ f (c 0) ∆ f (c v) :=
    fun e ↦ ne _ _ h (symmDiff_right_inj.mp e)
  have hn : ¬(w 1 = 0 ∧ w 2 = 0 ∧ w 3 = 0) := by
    rintro ⟨a,b,d⟩
    simp only [a,b,d,add_zero] at hz
    fin_cases i <;> exact hi (by first | exact hz | exact a | exact b | exact d)
  refine ⟨nn _ (by decide),nn _ (by decide),dj _ _ (by decide),?_⟩
  exact fourth_of_relation (nn _ (by decide)) (nn _ (by decide)) (nn _ (by decide))
    (dj _ _ (by decide)) (dj _ _ (by decide)) (dj _ _ (by decide)) hn he

variable [Fintype I] {f g : E ≃ Finset I}

def SameFour (f g : E ≃ Finset I) :=
  ∀ c : Fin 4 → E, Function.Injective c → defect K f c = defect K g c

theorem rect_recovery (hn : 1 ≤ Fintype.card I) (h : SameFour K f g) (a b c d : E) :
    Rect K (f a) (f b) (f c) (f d) ↔ Rect K (g a) (g b) (g c) (g d) := by
  by_cases hi : Function.Injective ![a,b,c,d]
  · exact (rect_rank K f hi).trans ((four_rank K hn hi (h _ hi)) ▸ (rect_rank K g hi).symm)
  exact iff_of_false (fun he ↦ hi (rect_injective f he)) (fun he ↦ hi (rect_injective g he))

variable [Fintype E] [Fintype J]

theorem recover_all (hn : 4 ≤ Fintype.card I) (h : SameFour K f g)
    (L : Type) [Field L] (c : J → E) (j : ℕ) :
    hilbert L (chart f) c j = hilbert L (chart g) c j := by
  let o := f.symm ∅
  obtain ⟨π,hπ⟩ := chart_recovery K hn f g (rect_recovery K (by omega) h) o
  rw [← hilbert_center L (chart f) o,← hilbert_center L (chart g) o]
  exact hilbert_aligned L hπ c j

theorem higher (hn : 4 ≤ Fintype.card I) (h : SameFour K f g)
    (L : Type) [Field L] (c : J → E) : defect L f c = defect L g c := by
  exact sum_congr rfl fun j _ ↦ congrArg (Fintype.card J - ·) (recover_all K hn h L c j)

theorem recovered_distance (hn : 1 ≤ Fintype.card I) (h : SameFour K f g) (a b : E) :
    dist f a b = dist g a b :=
  folded_recovery K f g (rect_recovery K hn h) _ _

end DegreeInvariants.Collision
