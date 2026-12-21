module

public import DegreeInvariants.ChamberTransport

/-!
# Fixed point profiles of the full finite action

Remove a translation orbit containing a fixed sheet whenever possible.
Once none remains, an involution pairs up all remaining sheets. This
gives the precise affine decomposition and the even excess degree.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber.Transport
open Finset AddAction

variable {H G X : Type} [AddCommGroup H] [AddCommGroup G] [AddAction G X]
  {p : Transport H G X} {U : Finset X}

structure Invariant (p : Transport H G X) (U : Finset X) : Prop where
  loops : ∀ (g : G) (y : X), y ∈ U → g +ᵥ y ∈ U
  reflects : ∀ s y, y ∈ U → p.reflection s y ∈ U

variable [Fintype X] [DecidableEq X]

theorem remove_part (h : Invariant p U) {x : X} {s₀ : H}
    (hx : p.reflection s₀ x = x) :
    Invariant p (U \ part G x) := by
  have back (g : G) : g +ᵥ x ∈ part G x := (part_iff _ _).mpr ⟨g,rfl⟩
  constructor
  · intro g y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨h.loops g _ hy,fun hm ↦ hn ?_⟩
    obtain ⟨q,hq⟩ := (part_iff _ _).mp hm
    exact (part_iff _ _).mpr ⟨-g+q,by rw [add_vadd,hq,neg_vadd_vadd]⟩
  intro s y hy
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  refine mem_sdiff.mpr ⟨h.reflects s _ hy,fun hm ↦ hn ?_⟩
  obtain ⟨q,hq⟩ := (part_iff _ _).mp hm
  have e : p.reflection s (q +ᵥ x) = y := by rw [hq,p.reflection_twice s y]
  have hc : p.conj x = -p.turn s₀ +ᵥ x := (neg_vadd_eq_iff.mpr hx.symm).symm
  rw [reflection,p.reverse,hc,← add_vadd,← add_vadd] at e
  rw [← e]
  exact back _

omit [Fintype X] in
theorem empty_case (h : Invariant p U)
    (hn : ¬ ∃ s, ∃ y ∈ U, p.reflection s y = y) :
    Admits H (p.count U) U.card := by
  have he : p.count U = 0 := by
    funext s
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hn ⟨s,y,(mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
  have ev : ∑ _y ∈ U, (1:Bit) = 0 := by
    refine sum_involution (fun y _ ↦ p.reflection 0 y) (by intros;decide)
      (fun y hy _ he ↦ hn ⟨0,y,hy,he⟩) (h.reflects 0) (fun y _ ↦ p.reflection_twice _ y)
  have ed : 2 ∣ U.card := (ZMod.natCast_eq_zero_iff U.card 2).mp (by simpa using ev)
  obtain ⟨m,hm⟩ := ed
  rw [he,hm,← zero_add (2*m)]
  exact Admits.empty.pad m

omit [Fintype X] in
theorem count_split (p : Transport H G X) {T U : Finset X} (ht : T ⊆ U) :
    p.count U = fun s ↦ p.count T s + p.count (U \ T) s := by
  funext s
  have de : U.filter (fun y ↦ p.reflection s y = y) =
      T.filter (fun y ↦ p.reflection s y = y) ∪ (U \ T).filter (fun y ↦ p.reflection s y = y) := by
    rw [← filter_union,union_comm,sdiff_union_of_subset ht]
  unfold count
  rw [de,card_union_of_disjoint]
  exact disjoint_left.mpr fun _ ha hb ↦ (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_filter.mp ha).1

theorem reduce (h : Invariant p U) : Admits H (p.count U) U.card := by
  classical
  induction U using strongInductionOn with
  | _ U ih =>
    by_cases e : ∃ s, ∃ y ∈ U, p.reflection s y = y
    · obtain ⟨s,x,hm,hx⟩ := e
      have hs : part G x ⊆ U := by
        intro y hy
        obtain ⟨g,rfl⟩ := (part_iff _ _).mp hy
        exact h.loops g _ hm
      have ne : (part G x).Nonempty := ⟨x,(part_iff _ _).mpr ⟨0,zero_vadd _ _⟩⟩
      have small := ih _ (sdiff_ssubset hs ne) (remove_part h hx)
      have : Finite (GroupAt G x) := Finite.of_equiv _ (sheet G x).symm
      have st := Admits.stable (p.component x s) small
      rw [← sheets x,add_comm,card_sdiff_add_card_eq_card hs,← p.count_part hx] at st
      rwa [p.count_split hs]
    exact empty_case h e

theorem profile [Module Bit H] [Fintype H] [DecidableEq H] (p : Transport H G X) :
    Profiles H (p.count univ) (Fintype.card X) := by
  rw [← classification,← card_univ]
  exact reduce ⟨fun _ _ _ ↦ mem_univ _,fun _ _ _ ↦ mem_univ _⟩

end DegreeInvariants.Chamber.Transport
