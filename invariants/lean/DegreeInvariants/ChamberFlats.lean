module

public import DegreeInvariants.FourChambers

/-!
# All affine subspaces contained in a marked set of sign patterns

The observed sign patterns need not fill the cube. A set is tested
using only completions inside the set. No absent labels are queried.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Finset

variable {E H : Type} [AddCommGroup H] [Module Bit H]

def Flat (h : E → H) (S : Finset E) : Prop :=
  S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∃ d ∈ S, h a + h b + h c = h d

theorem triple_test {h : E → H} {S : Finset E}
    (h₀ : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ∃ d ∈ S, h a + h b + h c = h d) (ne : S.Nonempty) : Flat h S := by
  refine ⟨ne,fun a ha b hb c hc ↦ ?_⟩
  by_cases h₁ : a = b
  · subst b
    exact ⟨c,hc,by rw [twice,zero_add]⟩
  by_cases h₂ : a = c
  · subst c
    exact ⟨b,hb,by rw [add_comm (h a),add_assoc,twice,add_zero]⟩
  by_cases h₃ : b = c
  · subst c
    exact ⟨a,ha,by rw [add_assoc,twice,add_zero]⟩
  exact h₀ a ha b hb c hc h₁ h₂ h₃

theorem distinct {h : E → H} (hi : Function.Injective h) {a b c d : E}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (he : h a + h b + h c = h d) :
    a ≠ d ∧ b ≠ d ∧ c ≠ d := by
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    rw [add_assoc,add_eq_left,cancel] at he
    exact hbc (hi he)
  · rintro rfl
    rw [add_comm (h a),add_assoc,add_eq_left,cancel] at he
    exact hac (hi he)
  rintro rfl
  rw [add_eq_right,cancel] at he
  exact hab (hi he)

variable [DecidableEq E]

theorem fourth {h : E → H} {a b c d : E} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Plane h {a,b,c,d} ↔ h a + h b + h c = h d := by
  have hs : ({a,b,c,d} : Finset E).card = 4 :=
    card_eq_four.mpr ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩
  rw [Plane,hs,and_iff_right rfl]
  simp only [sum_insert (show a ∉ ({b,c,d} : Finset E) by simp [hab,hac,had]),
    sum_insert (show b ∉ ({c,d} : Finset E) by simp [hbc,hbd]),sum_pair hcd,← add_assoc,cancel]

theorem flat_of_planes {h v : E → H} (hi : Function.Injective h)
    (e : ∀ S, Plane h S → Plane v S) {S : Finset E} (hh : Flat h S) : Flat v S := by
  refine triple_test ?_ hh.1
  intro a ha b hb c hc hab hac hbc
  obtain ⟨d,hd,hf⟩ := hh.2 a ha b hb c hc
  obtain ⟨had,hbd,hcd⟩ := distinct hi hab hac hbc hf
  rw [← fourth hab hac had hbc hbd hcd] at hf
  exact ⟨d,hd,(fourth hab hac had hbc hbd hcd).mp (e _ hf)⟩

theorem plane_iff_flat {h : E → H} (hi : Function.Injective h)
    {S : Finset E} (hs : S.card = 4) : Plane h S ↔ Flat h S := by
  have ne := card_pos.mp (show 0 < S.card by omega)
  have eq (a b c d : E) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
      (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
      (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : S = {a,b,c,d} :=
    (eq_of_subset_of_card_le (show ({a,b,c,d} : Finset E) ⊆ S by simp [Finset.insert_subset_iff,ha,hb,hc,hd])
      (le_of_eq (hs.trans (card_eq_four.mpr ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩).symm))).symm
  constructor
  · intro hp
    refine triple_test ?_ ne
    intro a ha b hb c hc hab hac hbc
    have ht : ({a,b,c} : Finset E).card = 3 := card_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
    obtain ⟨d,hd,hn⟩ := exists_mem_notMem_of_card_lt_card (show ({a,b,c} : Finset E).card <
      S.card by omega)
    simp only [mem_insert,mem_singleton,not_or] at hn
    have had := Ne.symm hn.1
    have hbd := Ne.symm hn.2.1
    have hcd := Ne.symm hn.2.2
    rw [eq a b c d ha hb hc hd hab hac had hbc hbd hcd] at hp
    exact ⟨d,hd,(fourth hab hac had hbc hbd hcd).mp hp⟩
  intro hf
  obtain ⟨a,b,c,_,hab,hac,_,hbc,_,_,e⟩ := card_eq_four.mp hs
  have ha : a ∈ S := by simp [e]
  have hb : b ∈ S := by simp [e]
  have hc : c ∈ S := by simp [e]
  obtain ⟨d,hd,he⟩ := hf.2 a ha b hb c hc
  obtain ⟨had,hbd,hcd⟩ := distinct hi hab hac hbc he
  rw [eq a b c d ha hb hc hd hab hac had hbc hbd hcd]
  exact (fourth hab hac had hbc hbd hcd).mpr he

theorem flat_iff_planes {h v : E → H} (hi : Function.Injective h) (vi : Function.Injective v) :
    (∀ S, Flat h S ↔ Flat v S) ↔ (∀ S, Plane h S ↔ Plane v S) := by
  constructor
  · intro e S
    by_cases hs : S.card = 4
    · rw [plane_iff_flat hi hs,plane_iff_flat vi hs,e]
    simp [Plane,hs]
  intro e S
  exact ⟨flat_of_planes hi (fun T ↦ (e T).mp),flat_of_planes vi (fun T ↦ (e T).mpr)⟩

end DegreeInvariants.Chamber
