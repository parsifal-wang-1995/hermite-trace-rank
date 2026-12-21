module

public import DegreeInvariants.MorseSheets

/-!
# A simultaneous inverse from orders along the real critical points

The maximum number of different levels visible on S is the rank of S.
One can take this maximum over the full flags alone. Those flags are
the local minima in the real separated covariance problem.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Morse
open Finset Genus Reciprocal

variable {E : Type} [LinearOrder E] {r s : Finset E → ℕ}
  {U S : Finset E} {p : E → E}

theorem bound (hr : RankAxioms r) (hp : p ∈ sheets r U) (hs : S ⊆ U) :
    levels S p ≤ r S := by
  induction U using Finset.strongInductionOn generalizing p S
  rename_i U ih
  rcases U.eq_empty_or_nonempty with rfl|hn
  · have : S = ∅ := by simpa using hs
    simp [this,levels]
  obtain ⟨F,hF,he,hm,a,ha,rfl⟩ := (member hn).mp hp
  have hut : F ⊂ U := ⟨hF,fun h ↦ he (h (min'_mem _ hn))⟩
  have hl := ih _ hut ha (S := S ∩ F) inter_subset_right
  rw [image_join he ha]
  split
  · rw [Nat.add_zero]
    exact hl.trans (hr.mono inter_subset_left)
  next h =>
    exact (Nat.add_le_add_right hl _).trans (closed_step hr (beta_closed hr hm) hs h)

theorem attain (hr : RankAxioms r) (hl : Loopless r) (hs : S ⊆ U) :
    ∃ p ∈ sheets r U, levels U p = r U ∧ levels S p = r S := by
  induction U using Finset.strongInductionOn generalizing S
  rename_i U ih
  rcases U.eq_empty_or_nonempty with rfl|hn
  · have : S = ∅ := by simpa using hs
    exact ⟨id,by simp,by simp [levels,hr.empty],by simp [this,levels,hr.empty]⟩
  have he := min'_mem U hn
  obtain ⟨F,hF,heF,hc,hk,hb⟩ := cutting hr hl hs he
  have hut : F ⊂ U := ⟨hF,fun h ↦ heF (h he)⟩
  obtain ⟨a,ha,hu,hs'⟩ := ih _ hut (S := S ∩ F) inter_subset_right
  have hm : mass r U F ≠ 0 := by simp [mass,beta_one hr hF hc hk]
  have hp := (member (r := r) (p := join (U.min' hn) F a) hn).mpr
    ⟨F,hF,heF,hm,a,ha,rfl⟩
  refine ⟨_,hp,?_,le_antisymm (bound hr hp hs) ?_⟩
  · rw [levels_join hF he heF ha,hu,hk]
  rw [image_join heF ha,hs']
  split
  next h => rw [inter_eq_left.mpr h,Nat.add_zero]
  exact hb

theorem maximum (hr : RankAxioms r) (hl : Loopless r) (hs : S ⊆ U) :
    IsGreatest {k : ℕ | ∃ p ∈ sheets r U, levels S p = k} (r S) := by
  obtain ⟨p,hp,_,eq⟩ := attain hr hl hs
  refine ⟨⟨p,hp,eq⟩,?_⟩
  rintro _ ⟨a,ha,rfl⟩
  exact bound hr ha hs

theorem full_maximum (hr : RankAxioms r) (hl : Loopless r) (hs : S ⊆ U) :
    IsGreatest {k : ℕ | ∃ p ∈ sheets r U, levels U p = r U ∧ levels S p = k} (r S) := by
  refine ⟨attain hr hl hs,?_⟩
  rintro _ ⟨a,ha,_,rfl⟩
  exact bound hr ha hs

variable [Fintype E]

theorem whole (hr : RankAxioms r) (hl : Loopless r) (hs : RankAxioms s) (ht : Loopless s) :
    sheets r univ = sheets s univ ↔ r = s := by
  constructor
  · intro he
    funext S
    have h := maximum hr hl (subset_univ S)
    rw [he] at h
    exact h.unique (maximum hs ht (subset_univ S))
  rintro rfl
  rfl

end DegreeInvariants.Morse
