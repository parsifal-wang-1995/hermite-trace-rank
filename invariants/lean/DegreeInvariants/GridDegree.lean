module

public import DegreeInvariants.GridPlane

/-!
# The two assignments on a rational grid have identical two-power tables
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reciprocal.Grid
open Genus Finset Submodule

variable {q : ℕ}

def swap : Equiv.Perm (Point q) := Equiv.swap N E

@[simp] theorem swap_N : swap (N (q := q)) = E := Equiv.swap_apply_left _ _
@[simp] theorem swap_E : swap (E (q := q)) = N := Equiv.swap_apply_right _ _

@[simp] theorem swap_cell (i j : Fin q) : swap (cell i j) = cell i j :=
  Equiv.swap_apply_of_ne_of_ne (by simp [cell,N]) (by simp [cell,E])

@[simp] theorem swap_symm : (swap (q := q)).symm = swap := Equiv.symm_swap _ _

theorem full_size (S : Finset (Point q)) (hn : N ∈ S)
    (he : v (E (q := q)) ∈ space v S) (i j : Fin q) (hc : cell i j ∈ S) : R S = 3 := by
  have ht : space v S = ⊤ := by
    apply Submodule.eq_top_iff'.mpr
    intro z
    have hz : z = z 0 • v (cell i j) + (z 1 - i.val * z 0) • v (E (q := q)) +
        (z 2 - j.val * z 0) • v (N (q := q)) := by
      funext k
      fin_cases k <;> simp [v] <;> ring
    rw [hz]
    exact add_mem (add_mem (smul_mem _ _ (vector_mem hc)) (smul_mem _ _ he))
      (smul_mem _ _ (vector_mem hn))
  change Module.finrank ℚ (space v S) = _
  rw [ht,finrank_top,Module.finrank_pi,Fintype.card_fin]

theorem rank_three (hq : 0 < q) : R (univ : Finset (Point q)) = 3 := by
  let i : Fin q := ⟨0,hq⟩
  exact full_size _ (mem_univ _) (vector_mem (mem_univ _)) i i (mem_univ _)

theorem different (hq : 2 ≤ q) :
    R (q := q) ≠ rationalRank (v (q := q) ∘ swap) := by
  let i : Fin q := ⟨0,by omega⟩
  let j : Fin q := ⟨1,by omega⟩
  have hne : j ≠ i := by simp [j,i]
  let S : Finset (Point q) := {N,cell i i,cell i j}
  have h1 : R S ≤ 2 := by
    rw [row_uniform i S (insert_subset (mem_insert_self _ _) (insert_subset
      ((mem_row _ _ _).mpr rfl) (singleton_subset_iff.mpr ((mem_row _ _ _).mpr rfl))))]
    exact min_le_right _ _
  let T := mirror.finsetCongr (swap.finsetCongr S)
  have ht : T = {N,cell i i,cell j i} := by
    simp only [T,S,Equiv.finsetCongr_apply,map_insert,map_singleton,Equiv.coe_toEmbedding,
      swap_N,swap_cell,mirror_E,mirror_cell]
  have hn : N ∈ T := by simp [ht]
  have ha : cell i i ∈ T := by simp [ht]
  have hb : cell j i ∈ T := by simp [ht]
  have h2 := full_size _ hn (across hn ha hb hne) i i ha
  intro hr
  have e := (congrFun hr S).trans ((rational_map v swap S).trans (mirror_rank _))
  exact (show ¬3 ≤ 2 by decide) (h2.symm.trans_le (e.symm.trans_le h1))

theorem mirror_reading (a b : ℕ) (F : Finset (Point q)) :
    reading a b R F = reading a b R (mirror.finsetCongr F) :=
  reading_natural a b mirror mirror_rank F

theorem north_zero (hq : 2 ≤ q) (a : ℕ) {S : Finset (Point q)}
    (hn : N ∈ S) (he : E ∉ S) (hs : S ≠ {N}) : reading a (a*q) R S = 0 := by
  rw [reading,two_factor _ _ (rational_axioms _)]
  by_cases hf : Flat R S
  · obtain ⟨i,rfl⟩ := flat_row hf hn he hs
    rw [invisible_line hq a (row_size i) (row_uniform i)]
    simp
  simp [outside_of_nonflat _ (rational_axioms _) hf]

theorem axis_zero (hq : 2 ≤ q) (a : ℕ) {S : Finset (Point q)}
    (hn : N ∉ S) (he : E ∈ S) (hs : S ≠ {E}) : reading a (a*q) R S = 0 := by
  rw [mirror_reading]
  apply north_zero hq
  · rw [Equiv.finsetCongr_apply,← mirror_E]
    exact mem_map_of_mem mirror.toEmbedding he
  · intro h
    rw [Equiv.finsetCongr_apply,← mirror_N] at h
    exact hn (mem_map' (f := mirror.toEmbedding) |>.mp h)
  intro h
  apply hs
  apply mirror.finsetCongr.injective
  rw [h,Equiv.finsetCongr_apply,map_singleton]
  rfl

theorem swap_same (S : Finset (Point q)) (h : N ∈ S ↔ E ∈ S) :
    swap.finsetCongr S = S := by
  ext x
  rw [Equiv.finsetCongr_apply,mem_map_equiv,swap_symm]
  rcases x with (t|⟨i,j⟩)
  · cases t
    · exact (show swap N ∈ S ↔ N ∈ S by rw [swap_N]; exact h.symm)
    exact (show swap E ∈ S ↔ E ∈ S by rw [swap_E]; exact h)
  change swap (cell i j) ∈ S ↔ _
  rw [swap_cell]

theorem swap_north (hq : 2 ≤ q) (a : ℕ) {S : Finset (Point q)}
    (hn : N ∈ S) (he : E ∉ S) :
    reading a (a*q) R S = reading a (a*q) R (swap.finsetCongr S) := by
  by_cases hs : S = {N}
  · subst S
    rw [mirror_reading]
    simp [Equiv.finsetCongr_apply]
  rw [north_zero hq a hn he hs]
  symm
  apply axis_zero hq
  · simp [Equiv.finsetCongr_apply,he]
  · simp [Equiv.finsetCongr_apply,hn]
  intro h
  apply hs
  apply swap.finsetCongr.injective
  rw [h,Equiv.finsetCongr_apply,map_singleton]
  simp

theorem identical (hq : 2 ≤ q) (a : ℕ) :
    twoCosts a (a*q) R = twoCosts a (a*q) (rationalRank (v (q := q) ∘ swap)) := by
  apply transform_injective
  funext S
  change reading _ _ _ _ = reading _ _ _ _
  rw [reading_natural _ _ swap (rational_map v swap)]
  by_cases h : N ∈ S ↔ E ∈ S
  · rw [swap_same S h]
  by_cases hn : N ∈ S
  · exact swap_north hq a hn (fun he ↦ h (iff_of_true hn he))
  have he : E ∈ S := Classical.byContradiction fun hh ↦ h (iff_of_false hn hh)
  symm
  have ht := swap_north (S := swap.finsetCongr S) hq a
    (by simp [Equiv.finsetCongr_apply,he])
    (by simp [Equiv.finsetCongr_apply,hn])
  rwa [show swap.finsetCongr (swap.finsetCongr S) = S from
    swap_symm ▸ swap.finsetCongr.symm_apply_apply S] at ht

end DegreeInvariants.Reciprocal.Grid
