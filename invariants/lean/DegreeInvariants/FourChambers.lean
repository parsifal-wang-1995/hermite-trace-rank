module

public import DegreeInvariants.BinaryObservation

/-!
# The four-label test for a binary affine plane

A dependence among at most four distinct lifted points over the binary
field must have support exactly four. It is the unique parallelogram
relation. The three-site tensor rules detect this support.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Finset Module Diagonal

variable {E H : Type} [AddCommGroup H] [Module Bit H]

theorem twice (x : H) : x+x = 0 := by
  calc
    x+x = ((1:Bit)+1) • x := by rw [add_smul,one_smul]
    _ = 0 := by rw [show (1:Bit)+1 = 0 by decide,zero_smul]

theorem cancel (x y : H) : x + y = 0 ↔ x = y :=
  ⟨fun h ↦ add_right_cancel (h.trans (twice y).symm),fun e ↦ e ▸ twice y⟩

def lift (h : E → H) (i : E) : Bit × H := (1,h i)
def Plane (h : E → H) (S : Finset E) : Prop := S.card = 4 ∧ ∑ i ∈ S, h i = 0

theorem small_relation [Fintype E] {h : E → H}
    (hi : Function.Injective h) (hn : Fintype.card E ≤ 4) :
    ¬LinearIndependent Bit (lift h) ↔ Fintype.card E = 4 ∧ ∑ i, h i = 0 := by
  classical
  rw [Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨c,he,i,hi'⟩
    let S := univ.filter fun j ↦ c j ≠ 0
    have es : (∑ j ∈ S, lift h j) = 0 := by
      rw [← he]
      unfold S
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      rcases dichotomy (c j) with hh|hh <;> simp [hh]
    have hz : (S.card:Bit) = 0 := by
      have hh := congrArg (AddMonoidHom.fst Bit H) es
      simpa [map_sum,lift] using hh
    have hx : ∑ j ∈ S, h j = 0 := by
      have hh := congrArg (AddMonoidHom.snd Bit H) es
      simpa [map_sum,lift] using hh
    have hc := card_le_univ S
    have hp : 0 < S.card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi'⟩⟩
    have hd : 2 ∣ S.card := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hne : S.card ≠ 2 := by
      intro bad
      obtain ⟨a,b,hab,hab'⟩ := card_eq_two.mp bad
      rw [hab',sum_pair hab] at hx
      exact hab (hi ((cancel _ _).mp hx))
    have hs : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ]; omega)
    exact ⟨by omega,hs ▸ hx⟩
  rintro ⟨hc,hh⟩
  have : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun _ ↦ 1,?_,Classical.arbitrary E,one_ne_zero⟩
  simp only [one_smul]
  apply Prod.ext
  · change (AddMonoidHom.fst Bit H) (∑ i, lift h i) = 0
    simp [map_sum,lift,hc]
    decide
  · change (AddMonoidHom.snd Bit H) (∑ i, lift h i) = 0
    simpa [map_sum,lift] using hh

theorem four_dependence {h : E → H} (hi : Function.Injective h)
    {S : Finset E} (hs : S.card ≤ 4) :
    ¬LinearIndependent Bit (fun i : ↥S ↦ lift h i.val) ↔ Plane h S := by
  have e := small_relation (h := fun i : ↥S ↦ h i.val) (hi.comp Subtype.val_injective)
    (by rwa [Fintype.card_coe])
  rw [Fintype.card_coe,← sum_subtype S (fun _ ↦ Iff.rfl)] at e
  exact e

variable [DecidableEq E] [Fintype (Dual Bit (Bit × H))]
  {O : Type} [CommRing O] {g : Integral O} {z : O}

theorem reading_planes (p : Laws g z) (ι : Bit →+* O)
    {h v : E → H} (hi : Function.Injective h) (vi : Function.Injective v) :
    (∀ S, S.Nonempty → S.card ≤ 4 →
      observation p (tests ι (lift h)) S = observation p (tests ι (lift v)) S) ↔
    ∀ S : Finset E, Plane h S ↔ Plane v S := by
  rw [measured_independence]
  constructor
  · intro e S
    by_cases hs : S.card ≤ 4
    · rw [← four_dependence hi hs,← four_dependence vi hs,e _ hs]
    simp [Plane,show S.card ≠ 4 by omega]
  intro e S hs
  apply not_iff_not.mp
  rw [four_dependence hi hs,four_dependence vi hs,e]

theorem blind (p : Laws g z) (ι : Bit →+* O)
    {h v : E → H} (hi : Function.Injective h) (vi : Function.Injective v) :
    ∀ S, S.Nonempty → S.card ≤ 3 →
      observation p (tests ι (lift h)) S = observation p (tests ι (lift v)) S := by
  rw [measured_independence]
  intro S hs
  apply not_iff_not.mp
  rw [four_dependence hi (hs.trans (by decide)),four_dependence vi (hs.trans (by decide))]
  simp [Plane,show S.card ≠ 4 by omega]

end DegreeInvariants.Chamber
