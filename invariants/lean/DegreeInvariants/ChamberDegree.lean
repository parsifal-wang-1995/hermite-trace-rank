module

public import DegreeInvariants.ChamberFlats

/-!
# Minimum costs of affine covers and the four-label hierarchy

Each affine subspace costs its index in the sign cube. The geometric
argument in the paper identifies the minimum with the least possible
generic complex degree for real existence on the marked chambers.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber
open Finset Diagonal Module

variable {E H : Type} [AddCommGroup H] [Module Bit H] [Fintype H]
  {h v : E → H} {S : Finset E}

def cost (H : Type) [Fintype H] (A : Finset E) := Fintype.card H / A.card
def bill (H : Type) [Fintype H] (L : List (Finset E)) := (L.map (cost H)).sum

structure Covers (h : E → H) (S : Finset E) (L : List (Finset E)) : Prop where
  legal : ∀ A ∈ L, Flat h A ∧ A ⊆ S
  all : ∀ i ∈ S, ∃ A ∈ L, i ∈ A

def Budget (h : E → H) (S : Finset E) (d : ℕ) : Prop :=
  ∃ L, Covers h S L ∧ bill H L ≤ d

theorem available [DecidableEq E] (h : E → H) (S : Finset E) : ∃ d, Budget h S d := by
  classical
  let L := S.toList.map fun i ↦ ({i} : Finset E)
  refine ⟨_,L,⟨?_,?_⟩,le_rfl⟩
  · intro A ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [mem_toList] at hi
    exact ⟨⟨singleton_nonempty _,by simp [twice]⟩,singleton_subset_iff.mpr hi⟩
  intro i hi
  exact ⟨{i},List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩,mem_singleton_self _⟩

variable [DecidableEq E]

open scoped Classical in
def minimum (h : E → H) (S : Finset E) := Nat.find (available h S)

theorem attained (h : E → H) (S : Finset E) : Budget h S (minimum h S) := by
  classical
  exact Nat.find_spec (available h S)

theorem minimum_le {d : ℕ} (hb : Budget h S d) : minimum h S ≤ d := by
  classical
  exact Nat.find_min' (available h S) hb

theorem budget_iff {d : ℕ} : Budget h S d ↔ minimum h S ≤ d := by
  refine ⟨minimum_le,fun he ↦ ?_⟩
  obtain ⟨L,hL,hb⟩ := attained h S
  exact ⟨L,hL,hb.trans he⟩

omit [DecidableEq E] [AddCommGroup H] [Module Bit H] in
theorem cost_pos (hi : Function.Injective h) (hs : S.Nonempty) : 0 < cost H S := by
  have e := Fintype.card_le_of_injective (fun i : ↥S ↦ h i.val) (hi.comp Subtype.val_injective)
  rw [Fintype.card_coe] at e
  exact Nat.div_pos e (card_pos.mpr hs)

theorem flat_minimum (hi : Function.Injective h) (hs : S.Nonempty) :
    Flat h S ↔ minimum h S ≤ cost H S := by
  rw [← budget_iff]
  constructor
  · intro hf
    exact ⟨[S],⟨by simpa using hf,fun i hi ↦ ⟨S,by simp,hi⟩⟩,by simp [bill]⟩
  rintro ⟨_|⟨A,_|⟨B,L⟩⟩,hL,hc⟩
  · obtain ⟨i,hj⟩ := hs
    obtain ⟨_,e,_⟩ := hL.all i hj
    contradiction
  · obtain ⟨hf,ha⟩ := hL.legal A (by simp)
    suffices A = S by rwa [← this]
    refine Subset.antisymm ha ?_
    intro i hj
    simpa using hL.all i hj
  obtain ⟨hf,ha⟩ := hL.legal A (by simp)
  have hb := cost_pos hi (hL.legal B (by simp)).1.1
  have e : cost H S ≤ cost H A :=
    Nat.div_le_div_left (card_le_card ha) (card_pos.mpr hf.1)
  simp only [bill,List.map_cons,List.sum_cons] at hc
  omega

theorem degrees_of_flats (e : ∀ S, Flat h S ↔ Flat v S) (S : Finset E) :
    minimum h S = minimum v S := by
  have be (d : ℕ) : Budget h S d ↔ Budget v S d := by
    unfold Budget
    refine exists_congr fun L ↦ and_congr_left' ?_
    exact ⟨fun a ↦ ⟨fun A ha ↦ ⟨(e A).mp (a.legal A ha).1,(a.legal A ha).2⟩,a.all⟩,
      fun a ↦ ⟨fun A ha ↦ ⟨(e A).mpr (a.legal A ha).1,(a.legal A ha).2⟩,a.all⟩⟩
  exact le_antisymm (minimum_le ((be _).mpr (attained v S)))
    (minimum_le ((be _).mp (attained h S)))

theorem four_costs (hi : Function.Injective h) (vi : Function.Injective v)
    (e : ∀ S : Finset E, S.card = 4 → minimum h S = minimum v S) :
    ∀ S, Plane h S ↔ Plane v S := by
  intro S
  by_cases hs : S.card = 4
  · have ne := card_pos.mp (show 0 < S.card by omega)
    rw [plane_iff_flat hi hs,plane_iff_flat vi hs,flat_minimum hi ne,flat_minimum vi ne,e S hs]
  simp [Plane,hs]

variable [Fintype (Dual Bit (Bit × H))] {O : Type} [CommRing O] {g : Integral O} {z : O}

theorem hierarchy (p : Laws g z) (ι : Bit →+* O) (hi : Function.Injective h)
    (vi : Function.Injective v) :
    (∀ S, S.Nonempty → S.card ≤ 4 →
      observation p (tests ι (lift h)) S = observation p (tests ι (lift v)) S) ↔
    (∀ S : Finset E, minimum h S = minimum v S) := by
  rw [reading_planes p ι hi vi]
  exact ⟨fun e ↦ degrees_of_flats ((flat_iff_planes hi vi).mpr e),
    fun e ↦ four_costs hi vi (fun S _ ↦ e S)⟩

end DegreeInvariants.Chamber
