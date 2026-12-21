module

public import DegreeInvariants.CompleteTuples

/-!
# The factorial discrepancy at the next genus

For h ≥ 3, h-vertex edges are labels. The complete tuples realizing the
chosen profile are in bijection with all permutations of the labels on the
even side. There are none on the odd side. All incomplete terms cancel.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {d : ℕ} {s : Bool}

theorem complete_star (h : 3 ≤ Fintype.card I)
    {A : Inputs I (Edge I) d} (hA : A ∈ complete (Edge I) d s (target I)) :
    s = false ∧ ∃ a : Equiv.Perm (Edge I), star d a = A := by
  obtain ⟨eq,full⟩ := mem_complete.mp hA
  have size (i : I) : (A i).card = 2*(Fintype.card I - 1)+1 :=
    congrArg Prod.fst (congrFun eq (.inl i))
  have big (e : Edge I) : (either A e).card = 4*(Fintype.card I - 1)-1 :=
    congrArg Prod.fst (congrFun eq (.inr (true,e)))
  have hh (e : Edge I) : Hit s (both A e) :=
    (hit_iff_rank (congrArg Prod.fst (congrFun eq (.inr (false,e))))).mpr
      (congrArg Prod.snd (congrFun eq (.inr (false,e))))
  unfold Hit at hh
  choose F a hf ha hb using hh
  have sur : Function.Surjective a := by
    intro l
    obtain ⟨G,pos,he⟩ := mem_visible.mp
      (show l ∈ visible A by rw [full]; exact mem_univ _)
    rcases pos with i|⟨b,e⟩
    · change A i = _ at he
      have t := size i
      rw [he,line_card] at t
      omega
    cases b
    · change both A e = _ at he
      rw [hb e] at he
      exact ⟨e,(line_eq he).2⟩
    change either A e = _ at he
    have t := big e
    rw [he,line_card] at t
    omega
  have bij := (Fintype.bijective_iff_surjective_and_card a).mpr ⟨sur,rfl⟩
  have key : Arrangement A F a := ⟨size,hb,bij.1⟩
  have emp : F = fun _ => ∅ := funext (key.empty sur ha)
  have hpos : 0 < Fintype.card (Edge I) := by
    rw [edge_count]
    exact Nat.choose_pos (by omega)
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp hpos
  constructor
  · rw [← hf e,emp]
    rfl
  refine ⟨Equiv.ofBijective a bij,?_⟩
  funext i
  obtain ⟨e,he⟩ := incident_exists (by omega : 2 ≤ Fintype.card I) i
  rw [key.shape he,emp]
  rfl

theorem factorial_gap (d : ℕ) (h : 3 ≤ Fintype.card I) :
    freq (rank (L := Edge I) (d := d) false) (target I) =
      freq (rank (L := Edge I) (d := d) true) (target I) +
        (Fintype.card (Edge I)).factorial := by
  classical
  apply gap_of_complete
  · have eq : complete (Edge I) d false (target I) =
        univ.image (star (I := I) d) := by
      ext A
      constructor
      · intro hA
        obtain ⟨_,a,rfl⟩ := complete_star h hA
        exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
      intro hA
      obtain ⟨a,_,rfl⟩ := mem_image.mp hA
      exact star_complete h a
    rw [eq,card_image_of_injective _ (star_injective _),card_univ,Fintype.card_perm]
  · apply eq_empty_of_forall_notMem
    intro A hA
    exact Bool.noConfusion (complete_star h hA).1

end DegreeInvariants.Genus
