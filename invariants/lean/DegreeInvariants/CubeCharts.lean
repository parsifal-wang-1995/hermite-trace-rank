module

public import DegreeInvariants.FoldedCoordinates

/-!
# From a cube chart to homogeneous coordinates

The extra coordinate is positive. Taking the complement of a negative
set supplies the other lift of the same projective sign vector.
-/

@[expose] public section
namespace DegreeInvariants.Collision
open Finset
open scoped symmDiff

variable {I E : Type} [DecidableEq I] [Fintype I]

def chart (f : E ≃ Finset I) (x : E) : Finset (Option I) :=
  (f x).map Function.Embedding.some

omit [DecidableEq I] [Fintype I] in
theorem some_mem (A : Finset I) (i : I) :
    some i ∈ A.map Function.Embedding.some ↔ i ∈ A := by
  simp [mem_map]

omit [DecidableEq I] [Fintype I] in
theorem none_out (A : Finset I) : none ∉ A.map Function.Embedding.some := by
  simp [mem_map]

theorem chart_exists (f : E ≃ Finset I) (A : Finset (Option I)) (hn : none ∉ A) :
    ∃ x, chart f x = A := by
  let S := univ.filter fun i ↦ some i ∈ A
  refine ⟨f.symm S,?_⟩
  rw [chart,Equiv.apply_symm_apply]
  ext i
  cases i with
  | none => exact iff_of_false (none_out _) hn
  | some i => simp only [some_mem,S,mem_filter,mem_univ,true_and]

theorem chart_complete (f : E ≃ Finset I) : Complete (chart f) := by
  intro A
  by_cases h : none ∈ A
  · obtain ⟨x,hx⟩ := chart_exists f Aᶜ (by simpa using h)
    exact ⟨x,.inr hx⟩
  obtain ⟨x,hx⟩ := chart_exists f A h
  exact ⟨x,.inl hx⟩

theorem chart_gap (f : E ≃ Finset I) (x y : E) :
    gap (chart f x) (chart f y) = dist f x y := by
  have e : chart f x ∆ chart f y = (f x ∆ f y).map Function.Embedding.some := by
    ext i
    cases i with
    | none => simp [chart,mem_symmDiff]
    | some i => simp only [chart,some_mem,mem_symmDiff]
  rw [gap,e,card_map,Fintype.card_option,dist]

theorem chart_recovery [Fintype E] (K : Type) [Field K] [CharZero K] (hn : 4 ≤ Fintype.card I)
    (f g : E ≃ Finset I) (h : ∀ a b c d, Rect K (f a) (f b) (f c) (f d) ↔
                                           Rect K (g a) (g b) (g c) (g d)) (o : E) :
    ∃ π : Equiv.Perm (Option I), Aligned (center (chart f) o) (center (chart g) o) π := by
  refine isometry (by rw [Fintype.card_option]; omega) (chart_complete f) (fun x y ↦ ?_) o
  rw [chart_gap,chart_gap,folded_recovery K f g h]

end DegreeInvariants.Collision
