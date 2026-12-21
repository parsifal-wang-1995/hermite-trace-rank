module

public import DegreeInvariants.MomentBlocks

/-!
# Exact difference of weighted moments

Incomplete tuples cancel by a relabelling. Complete tuples with a
host reduce to one permutation for each ordering of a block's lines.
The odd-even discrepancy over the blocks factors over the labels.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Overlap
open Genus Finset

variable {L : Type} [Fintype L] [DecidableEq L] {d : ℕ}

def swapMissing (A : Inputs L L d) :=
  if h : seen A = univ then A else moveAll (missing (seen A) h) A

theorem seen_swap (A : Inputs L L d) : seen (swapMissing A) = seen A := by
  unfold swapMissing
  split
  · rfl
  apply seen_move

theorem swap_twice : Function.Involutive (swapMissing (L := L) (d := d)) := by
  intro A
  by_cases h : seen A = univ
  · simp [swapMissing,h]
  have hh : seen (swapMissing A) ≠ univ := by rw [seen_swap]; exact h
  rw [swapMissing,dite_eq_right hh]
  simp only [seen_swap]
  simp only [swapMissing,dite_eq_right h]
  funext i
  exact move_twice (missing (seen A) h) (A i)

theorem swap_aligned {A : Inputs L L d} (h : seen A ≠ univ) :
    Aligned (rank false) (rank true) A (swapMissing A) := by
  let e := missing (seen A) h
  rw [swapMissing,dite_eq_right h]
  let p : Equiv.Perm (Ground L d) := (show Function.Involutive (turn e) from turn_twice e).toPerm
  refine ⟨⟨p,fun i x ↦ ?_⟩,fun i ↦ ?_⟩
  · change x ∈ A i ↔ turn e x ∈ (A i).image (turn e)
    refine ⟨fun ht ↦ mem_image_of_mem _ ht,?_⟩
    intro ht
    obtain ⟨y,hy,he⟩ := mem_image.mp ht
    exact (turn_injective e he) ▸ hy
  have hm : ∀ F, A i ≠ line d F e :=
    fun F he ↦ missing_spec _ h (mem_seen.mpr ⟨i,F,he⟩)
  exact (move_rank hm false).symm

def cost (w : Weight) (s : Bool) (A : Inputs L L d) :=
  part (width L) (fun _ ↦ w) (rank s) A

theorem cancel_missing (d : ℕ) (w : Weight) :
    (∑ A : Inputs L L d with seen A ≠ univ, cost w false A) =
      ∑ A : Inputs L L d with seen A ≠ univ, cost w true A := by
  apply sum_bijective _ swap_twice.bijective
  · simp [seen_swap]
  exact fun _ h ↦ part_aligned _ _ (swap_aligned (mem_filter.mp h).2)

theorem complete_costs [Nonempty L] (d : ℕ) (w : Weight) (s : Bool) :
    (∑ A : Inputs L L d with seen A = univ, cost w s A) =
      ∑ p : Index L, cost w s (bundle d p) := by
  classical
  rw [← sum_image (bundle_injective d).injOn]
  symm
  refine sum_subset (fun A ha ↦ ?_) (fun A ha hn ↦ ?_)
  · obtain ⟨p,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,bundle_complete _ _⟩
  have hn' : ¬(hosts (width L) A).Nonempty := by
    intro h
    obtain ⟨p,hp⟩ := complete_bundle (mem_filter.mp ha).2 h
    exact hn (mem_image.mpr ⟨p,mem_univ _,hp⟩)
  rw [cost,part,not_nonempty_iff_eq_empty.mp hn',card_empty,Nat.cast_zero,zero_mul]

def entries (d : ℕ) (w : Weight) (s : Bool) (F : Finset L) :=
  ∏ e : L, w 3 (rank s (line d F e))

theorem bundle_cost [Nonempty L] (w : Weight) (s : Bool) (p : Index L) :
    cost w s (bundle d p) = entries d w s p.1 := by
  rw [cost,part,bundle_host,Nat.cast_one,one_mul]
  simp only [bundle,line_card,entries]
  exact Fintype.prod_equiv p.2 _ _ fun _ ↦ rfl

theorem cost_difference [Nonempty L] (d : ℕ) (w : Weight) :
    moment (Fintype.card L) (width L) w (rank (L := L) (d := d) false) -
    moment (Fintype.card L) (width L) w (rank (L := L) (d := d) true) =
      (Fintype.card L).factorial * (∑ F : Finset L, (entries d w false F - entries d w true F)) := by
  have step (s : Bool) :
      moment (Fintype.card L) (width L) w (rank (L := L) (d := d) s) =
      (∑ p : Index L, cost w s (bundle d p)) +
      ∑ A : Inputs L L d with seen A ≠ univ, cost w s A := by
    rw [← constant_moment, moment_expand,← complete_costs]
    exact (sum_filter_add_sum_filter_not _ _ (cost w s)).symm
  rw [step,step,cancel_missing,add_sub_add_right_eq_sub,← sum_sub_distrib]
  simp only [bundle_cost,Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul]
  rw [← mul_sum]

end DegreeInvariants.Overlap
