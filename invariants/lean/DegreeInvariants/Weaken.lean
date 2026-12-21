module

public import DegreeInvariants.Matching

/-!
# Fewer observations, complementary ranks and the number of bases
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reconstruction
open Finset Genus

variable {E F I J : Type} [DecidableEq E] [DecidableEq F]
    {r : Finset E → ℕ} {s : Finset F → ℕ}

def Transfer (r : Finset E → ℕ) (s : Finset F → ℕ) : Prop :=
  ∀ B, ∃ A, A.card = B.card ∧ r A = s B

omit [DecidableEq E] in
theorem Transfer.identical (r : Finset E → ℕ) : Transfer r r := fun B ↦ ⟨B,rfl,rfl⟩

theorem Match.transfer [Nonempty I] (hm : Match I r s) : Transfer r s := by
  intro B
  obtain ⟨A,ha,hb⟩ := hm.symm.covers B
  exact ⟨A,ha.symm,hb.symm⟩

variable [Fintype E] [Fintype F]

theorem Transfer.duals (h : Transfer r s) (hn : Fintype.card E = Fintype.card F)
    (hr : r univ = s univ) : Transfer (dual r) (dual s) := by
  intro B
  obtain ⟨A,he,hh⟩ := h Bᶜ
  have hc : Aᶜ.card = B.card := by
    rw [card_compl,he,card_compl,hn]
    have := card_le_univ B
    omega
  exact ⟨Aᶜ,hc,by rw [dual,dual,compl_compl,hh,hr,hc]⟩

/-- Restrict a prescribed bijection by padding missing inputs by the empty
set. Keeping the joint lifts lets stronger tables reuse the same map. -/
theorem restrict_match [Nonempty I] [Fintype J] (f : J ↪ I)
    (e : (I → Finset E) ≃ (I → Finset F)) (he : ∀ A, Align r s A (e A)) :
    ∃ g : (J → Finset E) ≃ (J → Finset F), ∀ A, ∃ C, C ∘ f = A ∧ e C ∘ f = g A := by
  classical
  have hn := Match.ground (r := r) (s := s) (I := I) ⟨e,he⟩
  let pad (A : J → Finset E) := Function.extend f A (fun _ ↦ ∅)
  have h₀ (A : J → Finset E) (i : I) (h : ¬ ∃ j, f j = i) : e (pad A) i = ∅ := by
    apply card_eq_zero.mp
    rw [← (he (pad A)).size]
    simp only [pad,Function.extend_apply' _ _ _ h,card_empty]
  have h₁ (A : J → Finset E) : pad A ∘ f = A :=
    funext fun i ↦ f.injective.extend_apply A (fun _ ↦ ∅) i
  let g (A : J → Finset E) := e (pad A) ∘ f
  have hi : Function.Injective g := by
    intro A B hab
    have heq : e (pad A) = e (pad B) := by
      funext i
      by_cases h : ∃ j, f j = i
      · obtain ⟨j,rfl⟩ := h
        exact congrFun hab j
      rw [h₀ A i h,h₀ B i h]
    rw [← h₁ A,← h₁ B,e.injective heq]
  have hb : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by simp [hn]⟩
  exact ⟨Equiv.ofBijective g hb,fun A ↦ ⟨pad A,h₁ A,rfl⟩⟩

theorem Match.down [Nonempty I] [Fintype J] (hm : Match I r s) (f : J ↪ I) : Match J r s := by
  obtain ⟨e,he⟩ := hm
  obtain ⟨g,hg⟩ := restrict_match f e he
  refine ⟨g,fun A ↦ ?_⟩
  obtain ⟨C,hc,hb⟩ := hg A
  have ha := (he C).part f
  rwa [hc,hb] at ha

theorem Match.fewer [Nonempty I] [Fintype I] [Fintype J] (hm : Match I r s)
    (hle : Fintype.card J ≤ Fintype.card I) : Match J r s := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hle
  exact hm.down f

private theorem base_le (hm : Match Unit r s) (hf : r univ = s univ) :
    (bases r).card ≤ (bases s).card := by
  obtain ⟨e,he⟩ := hm
  let lift := fun A : Finset E ↦ ((fun _ : Unit ↦ A) : Unit → Finset E)
  refine card_le_card_of_injOn (fun A ↦ e (lift A) ()) ?_ ?_
  · intro A hA
    have h := he (lift A)
    have hx := mem_bases.mp hA
    apply mem_bases.mpr
    constructor
    · rw [← h.rank,← h.size]
      exact hx.indep
    rw [← h.rank,← hf]
    exact hx.span
  intro A _ B _ h
  have hu : e (lift A) = e (lift B) := funext fun _ ↦ h
  exact congrFun (e.injective hu) ()

theorem Match.nbases [Nonempty I] (hm : Match I r s) (hf : r univ = s univ) :
    (bases r).card = (bases s).card := by
  let f : Unit ↪ I := ⟨fun _ ↦ Classical.arbitrary I, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have h := hm.down f
  exact le_antisymm (base_le h hf) (base_le h.symm hf.symm)

omit [Fintype E] [Fintype F] in
theorem full_zero (hr : RankAxioms r) (hs : RankAxioms s) (h : Transfer r s)
    (A : Finset E) (B : Finset F) (ha : ∀ e, e ∈ A ↔ r {e} = 0)
    (hb : s B = 0) (he : A.card = B.card) :
    ∀ e, e ∈ B ↔ s {e} = 0 := by
  intro e
  refine ⟨(zero_iff hs).mp hb e,?_⟩
  intro hl
  by_contra hne
  have hu : s (insert e B) = 0 := by
    rw [zero_iff hs]
    intro x hx
    rcases mem_insert.mp hx with rfl|hx'
    · exact hl
    exact (zero_iff hs).mp hb x hx'
  obtain ⟨A',he',ha'⟩ := h (insert e B)
  have hi : A' ⊆ A := fun x hx ↦ (ha x).mpr
    ((zero_iff hr).mp (ha'.trans hu) x hx)
  have := card_le_card hi
  rw [card_insert_of_notMem hne] at he'
  omega

end DegreeInvariants.Reconstruction
