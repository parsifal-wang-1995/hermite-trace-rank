module

public import DegreeInvariants.FiniteMonodromy

/-!
# A measurement theorem for marked real regions

Relabel the finite affine cover by the given injection. The four-label
three-site hierarchy determines every feasible sheet budget in the
orbit model. The lower bound applies to any finite transport realizing
the specified real region.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Finset Module Diagonal

variable {E H : Type} [AddCommGroup H] [Module Bit H] (h : E ↪ H)
  {S : Finset E} {L : List (Finset E)}

omit [Module Bit H] in
theorem flat_map (S : Finset E) : Flat h S ↔ Flat id (S.map h) := by
  constructor
  · intro a
    refine ⟨map_nonempty.mpr a.1,?_⟩
    intro x hx y hy z hz
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hy
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hz
    obtain ⟨l,hl,he⟩ := a.2 i hi j hj k hk
    exact ⟨h l,mem_map_of_mem h hl,he⟩
  intro a
  refine ⟨map_nonempty.mp a.1,?_⟩
  intro i hi j hj k hk
  obtain ⟨x,hx,he⟩ := a.2 _ (mem_map_of_mem h hi) _ (mem_map_of_mem h hj) _ (mem_map_of_mem h hk)
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hx
  exact ⟨l,hl,he⟩

omit [Module Bit H] in
theorem covers_map : Covers h S L ↔ Covers id (S.map h) (L.map (Finset.map h)) := by
  constructor
  · intro a
    constructor
    · intro A ha
      obtain ⟨B,hb,rfl⟩ := List.mem_map.mp ha
      obtain ⟨hf,hs⟩ := a.legal B hb
      exact ⟨(flat_map h B).mp hf,map_subset_map.mpr hs⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    obtain ⟨A,ha,hm⟩ := a.all i hi
    exact ⟨A.map h,List.mem_map.mpr ⟨A,ha,rfl⟩,mem_map_of_mem h hm⟩
  intro a
  constructor
  · intro A ha
    obtain ⟨hf,hs⟩ := a.legal _ (List.mem_map.mpr ⟨A,ha,rfl⟩)
    exact ⟨(flat_map h A).mpr hf,map_subset_map.mp hs⟩
  intro i hi
  obtain ⟨B,hb,hm⟩ := a.all _ (mem_map_of_mem h hi)
  obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hb
  obtain ⟨x,hx,e⟩ := mem_map.mp hm
  exact ⟨A,ha,(h.injective e) ▸ hx⟩

variable [Fintype H] [DecidableEq E] [DecidableEq H]

omit [DecidableEq E] [DecidableEq H] [Module Bit H] [AddCommGroup H] in
theorem bill_map (L : List (Finset E)) : bill H (L.map (Finset.map h)) = bill H L := by
  simp [bill,Function.comp_def,cost]
  rfl

theorem marked_region (n : ℕ) :
    RealRegion (S.map h) n ↔ minimum h S ≤ n := by
  rw [least_degree,← budget_iff,← budget_iff]
  constructor
  · rintro ⟨L,hL,hb⟩
    let r := fun A : Finset H ↦ A.preimage h h.injective.injOn
    have e : (L.map r).map (Finset.map h) = L := by
      rw [List.map_map]
      conv => rhs; rw [← List.map_id L]
      apply List.map_congr_left
      intro A ha
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        exact mem_preimage.mp hi
      intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ((hL.legal A ha).2 hx)
      exact mem_map_of_mem _ (mem_preimage.mpr hx)
    refine ⟨L.map r,(covers_map h).mpr (e.symm ▸ hL),?_⟩
    rwa [← bill_map h,e]
  rintro ⟨L,hL,hb⟩
  exact ⟨_,(covers_map h).mp hL,by rwa [bill_map]⟩

theorem lower_bound {G X : Type} [AddCommGroup G] [AddAction G X]
    [Fintype X] [DecidableEq X] (p : Transport H G X)
    (supports : ∀ s, 0 < p.count univ s ↔ s ∈ S.map h) :
    minimum h S ≤ Fintype.card X :=
  (marked_region h _).mp ⟨_,_,p.reduce ⟨fun _ _ _ ↦ mem_univ _,
    fun _ _ _ ↦ mem_univ _⟩,le_of_eq card_univ,supports⟩

variable [Fintype (Dual Bit (Bit × H))] {O : Type} [CommRing O] {g : Integral O} {z : O}

theorem inverse (v : E ↪ H) (p : Laws g z) (ι : Bit →+* O) :
    (∀ S, S.Nonempty → S.card ≤ 4 →
      observation p (tests ι (lift h)) S = observation p (tests ι (lift v)) S) ↔
    ∀ S : Finset E, ∀ n, RealRegion (S.map h) n ↔ RealRegion (S.map v) n := by
  rw [hierarchy p ι h.injective v.injective]
  simp only [marked_region]
  exact ⟨fun e S n ↦ by rw [e],fun e S ↦ le_antisymm ((e S _).mpr le_rfl) ((e S _).mp le_rfl)⟩

end DegreeInvariants.Chamber
