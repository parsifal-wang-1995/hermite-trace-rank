module

public import DegreeInvariants.MixedDegrees
public import DegreeInvariants.ChainRecovery

/-!
# Mixed degree totals from the three-step action

A pair (A,S) is in bijection with the chain S∩A ⊆ S ⊆ S∪A.
This gives a formula for the generating polynomial evaluated at
arbitrary integer weights. Apply injectivity of the chain reading.
-/

@[expose] public section
namespace DegreeInvariants.Reciprocal
open Chains Genus Finset

abbrev Triple (E : Type) := Finset E × Finset E × Finset E
variable {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

def triples (E : Type) [Fintype E] [DecidableEq E] : Finset (Triple E) :=
  univ.filter fun p ↦ p.1 ⊆ p.2.1 ∧ p.2.1 ⊆ p.2.2

def record (r : Finset E → ℕ) (p : Triple E) : Jumps 3 :=
  fun i ↦ if i = 0 then (p.1.card,r p.1) else if i = 1 then
    (p.2.1.card-p.1.card,r p.2.1-r p.1)
    else (p.2.2.card-p.2.1.card,r p.2.2-r p.2.1)

def decode (rank : ℕ) (t u : ℤ) (a : Jumps 3) : ℤ :=
  u^((a 0).1+(a 2).1) * ((-1)^(rank+((a 0).1+(a 1).1)) *
    t^((a 0).2+(rank-((a 0).2+(a 1).2+(a 2).2))) * (t+1)^(a 1).2)

def allTriples (r : Finset E → ℕ) : Multiset (Jumps 3) :=
  (triples E).val.map (record r)

def mixedTotal (r : Finset E → ℕ) (t u : ℤ) :=
  ∑ A : Finset E, u^A.card * mixed r t A

variable {r : Finset E → ℕ} {s : Finset F → ℕ}

theorem mixed_chains (hr : RankAxioms r) (t u : ℤ) :
    mixedTotal r t u = ((allTriples r).map (decode (r univ) t u)).sum := by
  rw [allTriples, Multiset.map_map]
  change mixedTotal r t u = ∑ p ∈ triples E, decode (r univ) t u (record r p)
  unfold mixedTotal mixed
  simp_rw [mul_sum]
  let f := fun p : Finset E × Finset E ↦ u^p.1.card *
    ((-1)^(r univ + p.2.card) * t^(r (p.2 ∩ p.1) + (r univ-r (p.2 ∪ p.1))) *
      (t+1)^(r p.2-r (p.2 ∩ p.1)))
  rw [← sum_product univ univ f]
  refine sum_bij' (fun p _ ↦ (p.2 ∩ p.1,p.2,p.2 ∪ p.1))
    (fun p _ ↦ (p.1 ∪ (p.2.2 \ p.2.1),p.2.1)) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ ↦ mem_filter.mpr ⟨mem_univ _, inter_subset_left,subset_union_left⟩
  · intro _ _
    simp
  · rintro ⟨A,S⟩ _
    simp only [Prod.mk.injEq,and_true]
    ext e
    simp only [mem_inter,mem_union,mem_sdiff]
    tauto
  · rintro ⟨B,S,T⟩ h
    obtain ⟨_,hb,hs⟩ := mem_filter.mp h
    change B ⊆ S at hb
    change S ⊆ T at hs
    simp only [Prod.mk.injEq,true_and]
    constructor <;> ext e <;> simp only [mem_union,mem_inter,mem_sdiff] <;>
      have h₁ : e ∈ B → e ∈ S := fun he ↦ hb he <;>
      have h₂ : e ∈ S → e ∈ T := fun he ↦ hs he <;> tauto
  rintro ⟨A,S⟩ _
  have h₁ : S ∩ A ⊆ S := inter_subset_left
  have h₂ : S ⊆ S ∪ A := subset_union_left
  have he : (S ∩ A).card + ((S ∪ A).card - S.card) = A.card := by
    have := card_union_add_card_inter S A
    have := card_le_card h₂
    omega
  simp [f,decode,record,Nat.add_sub_of_le (card_le_card h₁),
    Nat.add_sub_of_le (hr.mono h₁), Nat.add_sub_of_le (hr.mono h₂),he]

theorem action_to_mixed (hr : RankAxioms r) (hs : RankAxioms s)
    (he : r univ = s univ) (d D : ℕ) (hD : 6 < D)
    (h : action d D (allTriples r) = action d D (allTriples s)) (t u : ℤ) :
    mixedTotal r t u = mixedTotal s t u := by
  have hv := chain_recovery (l := 3) d (D := D) (by omega) h
  rw [mixed_chains hr,mixed_chains hs,he,hv]

end DegreeInvariants.Reciprocal
