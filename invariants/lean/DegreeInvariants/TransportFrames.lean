module

public import DegreeInvariants.Weaken

/-!
# The marker conditions are forced by the observed sizes and ranks

An aligned tuple on any rival has the same partition, basis, parallel
and series properties. Only single-set ranks and intersection sizes
are used.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reconstruction
open Finset Genus

variable {E F I J : Type} [DecidableEq E] [DecidableEq F]
    {r : Finset E → ℕ} {s : Finset F → ℕ}
    {P : Option I → Finset E} {P' : Option I → Finset F}
    {D : Finset E} {D' : Finset F}

omit [DecidableEq E] in
theorem Division.disjoint (h : Division r D P) {i j} (he : i ≠ j) :
    Disjoint (P i) (P j) :=
  disjoint_left.mpr fun _ hi hj ↦ he (h.unique hi hj)

variable [Fintype I]

private theorem transfer_cover (hp : Division r D P)
    (hs : ∀ i, (P i).card = (P' i).card) (hd : D.card = D'.card)
    (hsub : ∀ i, P' i ⊆ D')
    (hu : ∀ {i j x}, x ∈ P' i → x ∈ P' j → i = j) :
    ∀ x, x ∈ D' ↔ ∃ i, x ∈ P' i := by
  classical
  have he : univ.biUnion P = D := by ext; simp [hp.cover]
  have hc : (univ.biUnion P').card = D'.card := by
    rw [← hd,← he,card_biUnion,card_biUnion]
    · exact sum_congr rfl fun i _ ↦ (hs i).symm
    · exact fun _ _ _ _ hn ↦ hp.disjoint hn
    exact fun _ _ _ _ hn ↦ disjoint_left.mpr fun _ hi hj ↦ hn (hu hi hj)
  have hb : univ.biUnion P' ⊆ D' := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hsub i hi
  have he' := eq_of_subset_of_card_le hb hc.ge
  intro x
  rw [← he']
  simp

theorem move_division (hr : RankAxioms r) (hs : RankAxioms s)
    (ht : Transfer r s) (hp : Division r D P)
    (hc : ∀ i, (P i).card = (P' i).card) (hd : D.card = D'.card)
    (hsub : ∀ i, P' i ⊆ D')
    (hu : ∀ {i j : Option I}, i ≠ j → Disjoint (P' i) (P' j))
    (hh : ∀ i, r (P i) = s (P' i)) : Division s D' P' := by
  have he {i j x} (hi : x ∈ P' i) (hj : x ∈ P' j) : i = j := by
    by_contra hn
    exact disjoint_left.mp (hu hn) hi hj
  have h0 : s (P' none) = 0 := by
    rw [← hh,zero_iff hr]
    exact fun x hx ↦ (hp.zero x).mp hx
  exact ⟨transfer_cover hp hc hd hsub he,he,full_zero hr hs ht _ _ hp.zero h0 (hc none),
     fun i ↦ (hh _).symm.trans (hp.one i)⟩

variable [Fintype E] [Fintype F] [Fintype J] {M : Frame E I J} {N : Frame F I J}

theorem move_good (hr : RankAxioms r) (hs : RankAxioms s) (ht : Transfer r s)
    (he : Fintype.card E = Fintype.card F) (hf : r univ = s univ)
    (hm : Good r M) (h : Align r s M N) : Good s N := by
  have h₁ : (base M).card = (base N).card := h.size axis
  have h₂ : r (base M) = s (base N) := h.rank axis
  have hc (j) : N (dualSlot j) = (inCells N j)ᶜ :=
    h.complement he (i := inSlot j) (hm.dualize j)
  refine ⟨⟨h₂.symm.trans (hm.basis.indep.trans h₁),
    h₂.symm.trans (hm.basis.span.trans hf)⟩,?_,?_,hc⟩
  · apply move_division hr hs ht hm.outside (fun i ↦ h.size (outSlot i))
      (by rw [card_compl,card_compl,h₁,he])
    · intro i
      apply subset_compl_iff_disjoint_right.mpr
      exact h.disjoint (i := outSlot i) (j := axis)
        (subset_compl_iff_disjoint_right.mp (hm.outside.sub i))
    · intro i j hne
      exact h.disjoint (i := outSlot i) (j := outSlot j) (hm.outside.disjoint hne)
    exact fun i ↦ h.rank (outSlot i)
  apply move_division (dual_axioms hr) (dual_axioms hs) (ht.duals he hf) hm.inside
    (fun j ↦ h.size (inSlot j)) h₁
  · exact fun j ↦ h.sub (i := inSlot j) (j := axis) (hm.inside.sub j)
  · intro i j hne
    exact h.disjoint (i := inSlot i) (j := inSlot j) (hm.inside.disjoint hne)
  intro j
  have hcard : (inCells M j).card = (inCells N j).card := h.size (inSlot j)
  change dual r (inCells M j) = dual s (inCells N j)
  rw [dual,dual,← hm.dualize,← hc,hf,h.rank,hcard]

theorem move_same (hr : RankAxioms r) {M' : Frame E I J} (hm : Good r M)
    (h : Align r r M M') : Good r M' :=
  move_good hr hr (Transfer.identical _) rfl rfl hm h

end DegreeInvariants.Reconstruction
