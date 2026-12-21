module

public import DegreeInvariants.Overlap
public import DegreeInvariants.OneStep

/-!
# Strictness of the Venn rank table

Use k+1 possible lines in each pencil. A k-tuple leaves a line
label unused. A tuple of k+1 independent inputs can name all the
lines at a single center.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Overlap
open Genus Finset

variable {I L : Type} [Fintype I] [Fintype L] [DecidableEq L] {d : ℕ}

open Classical in
def seen (A : Inputs I L d) := univ.filter (fun e ↦ ∃ i F, A i = line d F e)

theorem mem_seen {A : Inputs I L d} {e : L} :
    e ∈ seen A ↔ ∃ i F, A i = line d F e := by classical simp [seen]

theorem small (A : Inputs I L d) (h : Fintype.card I < Fintype.card L) :
    seen A ≠ univ := by
  classical
  have ex (e : L) : ∃ F, e ∈ seen A → line d F e ∈ univ.image A := by
    by_cases he : e ∈ seen A
    · obtain ⟨i,F,hi⟩ := mem_seen.mp he
      exact ⟨F,fun _ ↦ mem_image.mpr ⟨i,mem_univ _,hi⟩⟩
    exact ⟨∅,fun hm ↦ (he hm).elim⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice ex
  have hc : (seen A).card ≤ (univ.image A).card :=
    card_le_card_of_injOn (fun e ↦ line d (f e) e) (fun e he ↦ hf e he)
      (fun _ _ _ _ eq ↦ (line_eq eq).2)
  intro he
  rw [he,card_univ] at hc
  exact h.not_ge (hc.trans (card_image_le.trans_eq card_univ))

theorem seen_move (A : Inputs I L d) (e : L) :
    seen (moveAll e A) = seen A := by
  ext l
  rw [mem_seen,mem_seen]
  constructor
  · rintro ⟨i,F,h⟩
    change move e (A i) = _ at h
    exact ⟨i,toggle e F,by rw [← move_line,← h,move_twice]⟩
  rintro ⟨i,F,h⟩
  exact ⟨i,toggle e F,by rw [moveAll,h,move_line]⟩

theorem lower (d : ℕ) (h : Fintype.card I < Fintype.card L) :
    Equal I (rank (L := L) (d := d) false) (rank (L := L) (d := d) true) := by
  let act (A : Inputs I L d) := moveAll (missing (seen A) (small A h)) A
  have h₁ : Function.Involutive act := by
    intro A
    change moveAll (missing (seen (act A)) (small (act A) h)) (act A) = A
    simp only [act,seen_move]
    funext i
    exact move_twice _ _
  refine ⟨h₁.toPerm,fun A ↦ ?_⟩
  let e := missing (seen A) (small A h)
  let p : Equiv.Perm (Ground L d) := (show Function.Involutive (turn e) from turn_twice e).toPerm
  change Aligned (rank false) (rank true) A (moveAll e A)
  refine ⟨⟨p,fun i x ↦ ?_⟩,fun i ↦ ?_⟩
  · change x ∈ A i ↔ turn e x ∈ (A i).image (turn e)
    refine ⟨fun h ↦ mem_image_of_mem _ h,?_⟩
    intro ht
    obtain ⟨y,hy,he⟩ := mem_image.mp ht
    exact (turn_injective e he) ▸ hy
  have hm : ∀ F, A i ≠ line d F e :=
    fun F he ↦ missing_spec _ (small A h) (mem_seen.mpr ⟨i,F,he⟩)
  exact (move_rank hm false).symm

theorem upper (d : ℕ) (h : 2 ≤ Fintype.card L) :
    ¬ Equal L (rank (L := L) (d := d) false) (rank (L := L) (d := d) true) := by
  rintro ⟨e,he⟩
  let A : Inputs L L d := fun i ↦ line d ∅ i
  obtain ⟨⟨p,hp⟩,hr⟩ := he A
  have ha (i : L) : Hit false (A i) :=
    hit_line.mpr ⟨by simp [parity],notMem_empty _⟩
  have align := aligned_align (show Aligned (rank false) (rank true) A (e A)
    from ⟨⟨p,hp⟩,hr⟩)
  have hh (i : L) : Hit true (e A i) :=
    (hit_iff_rank ((align.size i).symm.trans (ha i).card)).mpr
      ((hr i).symm.trans (rank_of_hit (ha i)))
  unfold Hit at hh
  choose F a hf ha' hb using hh
  have hi : Function.Injective a := by
    have heq (i : L) : (p (center d ∅)).1 = F i := by
      have hc := (hp i (center d ∅)).mp (by simp [A])
      rw [hb] at hc
      exact line_through hc
    intro i j hij
    have ht : e A i = e A j := by rw [hb i,hb j,hij,← heq i,← heq j]
    have eq : A i = A j := by ext x; rw [hp,hp,ht]
    exact (line_eq eq).2
  have hs := (Fintype.bijective_iff_injective_and_card a).mpr ⟨hi,rfl⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card L by omega)
  have empty : F i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨j,rfl⟩ := hs.2 x
    have h₁ := (hp i (center d ∅)).mp (by simp [A])
    have h₂ := (hp j (center d ∅)).mp (by simp [A])
    rw [hb] at h₁ h₂
    exact ha' j (((line_through h₁).symm.trans (line_through h₂)) ▸ hx)
  have := hf i
  rw [empty] at this
  contradiction

/-- Realizable on arbitrarily many points in the rational plane. -/
theorem overlap_strict (k : ℕ) (hk : 0 < k) (d : ℕ) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (u v : P → Fin 3 → ℚ),
      d < Fintype.card P ∧ Plane (rationalRank u) ∧ Plane (rationalRank v) ∧
      poly (Fin k) (rationalRank u) = poly (Fin k) (rationalRank v) ∧
      poly (Fin (k+1)) (rationalRank u) ≠ poly (Fin (k+1)) (rationalRank v) := by
  let L := Fin (k+1)
  have hl : 2 ≤ Fintype.card L := by simp [L]; omega
  obtain ⟨u,hu⟩ := rational_representation false d L
  obtain ⟨v,hv⟩ := rational_representation true d L
  refine ⟨Ground L d,inferInstance,inferInstance,u,v,lt_trans (by omega) (many_points hl d),?_⟩
  rw [hu,hv,poly_iff,ne_eq,poly_iff]
  exact ⟨plane hl d false,plane hl d true,lower d (by simp [L]),upper d hl⟩

end DegreeInvariants.Overlap
