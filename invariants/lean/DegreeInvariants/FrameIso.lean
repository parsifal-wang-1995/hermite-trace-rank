module

public import DegreeInvariants.ProbeTransfer

/-!
# Equal cell tables give isomorphic finite rank functions

Bijections of individual cells can be chosen independently. Their union
carries arbitrary subsets to subsets with the same pair of tests and the
same number of omitted basis elements.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reconstruction
open Genus Finset

variable {E F I J K : Type} [DecidableEq E] [DecidableEq F]
    [Fintype E] [Fintype F]
    {r : Finset E → ℕ} {s : Finset F → ℕ}
    {M : Frame E I J} {N : Frame F I J}

def piece (M : Frame E I J) : Option I ⊕ Option J → Finset E :=
  Sum.elim (outCells M) (inCells M)

theorem pieces_cover (hm : Good r M) (x : E) : ∃ i, x ∈ piece M i := by
  by_cases h : x ∈ base M
  · obtain ⟨j,hj⟩ := (hm.inside.cover x).mp h
    exact ⟨.inr j,hj⟩
  obtain ⟨i,hi⟩ := (hm.outside.cover x).mp (mem_compl.mpr h)
  exact ⟨.inl i,hi⟩

theorem unique_piece (hm : Good r M) (x : E) (i j : Option I ⊕ Option J)
    (hi : x ∈ piece M i) (hj : x ∈ piece M j) : i = j := by
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (hm.outside.unique hi hj)
  · exact (mem_compl.mp (hm.outside.sub _ hi) (hm.inside.sub _ hj)).elim
  · exact (mem_compl.mp (hm.outside.sub _ hj) (hm.inside.sub _ hi)).elim
  exact congrArg Sum.inr (hm.inside.unique hi hj)

omit [DecidableEq E] [DecidableEq F] in
private theorem join_maps (P : K → Finset E) (Q : K → Finset F)
    (hn : Fintype.card E = Fintype.card F)
    (hc : ∀ i, (P i).card = (Q i).card) (hp : ∀ x, ∃ i, x ∈ P i)
    (hu : ∀ x i j, x ∈ P i → x ∈ P j → i = j)
    (hv : ∀ x i j, x ∈ Q i → x ∈ Q j → i = j) :
    ∃ e : E ≃ F, ∀ i x, x ∈ P i ↔ e x ∈ Q i := by
  choose l hl using hp
  let f (i : K) := Finset.equivOfCardEq (hc i)
  let g := fun x ↦ (f (l x) ⟨x,hl x⟩).val
  have he (x) (i) (hx : x ∈ P i) : g x = (f i ⟨x,hx⟩).val := by
    have eq := hu x (l x) i (hl x) hx
    subst i
    rfl
  have hg (x) : g x ∈ Q (l x) := (f _ ⟨x,hl x⟩).property
  have hi : Function.Injective g := by
    intro x y h
    have h' := hg x
    rw [h] at h'
    have hu' := hv _ _ _ h' (hg y)
    have hy : y ∈ P (l x) := by rw [hu']; exact hl y
    rw [he x _ (hl x), he y _ hy] at h
    exact congrArg Subtype.val ((f (l x)).injective (Subtype.ext h))
  refine ⟨Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hn⟩),?_⟩
  intro i x
  change x ∈ P i ↔ g x ∈ Q i
  constructor
  · intro hx
    rw [he x i hx]
    exact Subtype.property _
  intro hx
  rw [hv _ _ _ hx (hg x)]
  exact hl x

theorem align_pieces (hm : Good r M) (hn : Good s N) (ha : Align r s M N)
    (hc : Fintype.card E = Fintype.card F) :
    ∃ e : E ≃ F, ∀ i x, x ∈ piece M i ↔ e x ∈ piece N i := by
  refine join_maps _ _ hc ?_ (pieces_cover hm) (unique_piece hm) (unique_piece hn)
  rintro (i|j)
  · exact ha.size (outSlot i)
  exact ha.size (inSlot j)

def Isomorphic (r : Finset E → ℕ) (s : Finset F → ℕ) : Prop :=
  ∃ e : E ≃ F, ∀ S, r S = s (S.map e.toEmbedding)

theorem tables_iso [Fintype I] [Fintype J] (hr : RankAxioms r) (hs : RankAxioms s)
    (hm : Good r M) (hn : Good s N) (ha : Align r s M N)
    (hc : Fintype.card E = Fintype.card F) (he : grid r M = grid s N) :
    Isomorphic r s := by
  obtain ⟨e,he'⟩ := align_pieces hm hn ha hc
  have hb (x) : x ∈ base M ↔ e x ∈ base N := by
    rw [hm.inside.cover,hn.inside.cover]
    exact exists_congr fun j ↦ he' (.inr j) x
  have ho (i x) : x ∈ outCells M i ↔ e x ∈ outCells N i := he' (.inl i) x
  have hi (j x) : x ∈ inCells M j ↔ e x ∈ inCells N j := he' (.inr j) x
  refine ⟨e,fun S ↦ ?_⟩
  let T := S.map e.toEmbedding
  have ht (x : E) : e x ∈ T ↔ x ∈ S := by simp [T]
  have htst : tests M S = tests N T := by
    apply Prod.ext
    · change touch (outCells M) S = touch (outCells N) T
      ext i
      rw [mem_touch,mem_touch,← e.exists_congr_right]
      exact exists_congr fun x ↦ and_congr (ho _ x) (ht x).symm
    change touch (inCells M) Sᶜ = touch (inCells N) Tᶜ
    ext j
    rw [mem_touch,mem_touch,← e.exists_congr_right]
    exact exists_congr fun x ↦ and_congr (hi _ x) (by simp [ht])
  have hsdi : (base M \ S).map e.toEmbedding = base N \ T := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp [hb,ht]
  have hcard := congrArg Finset.card hsdi
  rw [card_map] at hcard
  have hval : normRank r (base M) S = normRank s (base N) T := by
    rw [← grid_at hr hm (v := tests M S) rfl,← grid_at hs hn htst.symm,he]
  rw [normRank,normRank,hcard] at hval
  exact Nat.add_right_cancel hval

end DegreeInvariants.Reconstruction
