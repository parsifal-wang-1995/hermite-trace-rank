module

public import DegreeInvariants.MorseResponse
public import DegreeInvariants.MorseShift

/-!
# Restricting the covariance matrices while keeping all solutions

The restriction is made on the first two sites. All labels for the
solutions survive. Width k recovers every rank through k+1. If the
ambient rank is at most k+1 then all ranks are recovered.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Morse
open Finset Genus Reciprocal Diagonal Three

variable {n k : ℕ} {r s : Finset (Fin n) → ℕ}

theorem below_restrict (L : Multiset (Fin n → Fin n)) (S : Finset (Fin n)) (i : Fin n) :
    Below (L.map (restrict S)) S i ↔ Below L S i := by
  refine ⟨fun h p hp ↦ ?_,?_⟩
  · obtain ⟨j,hj,hle⟩ := h _ (Multiset.mem_map.mpr ⟨p,hp,rfl⟩)
    exact ⟨j,hj,by simpa only [restrict,ite_eq_left hj] using hle⟩
  intro h p hp
  obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hp
  obtain ⟨j,hj,hle⟩ := h _ hq
  exact ⟨j,hj,by simpa only [restrict,ite_eq_left hj]⟩

theorem observed_shift (hr : RankAxioms r) (hl : Loopless r) (hs : RankAxioms s)
    (ht : Loopless s) (h : ∀ S : Finset (Fin n), S.card ≤ k → observe S r = observe S s) :
    RanksThrough r s (k+1) := by
  apply (shift hr hl hs ht k).mp
  intro S hS i
  rw [← below_restrict (sheets r univ),← below_restrict (sheets s univ),
    (local_law S).mp (h S hS)]

section
variable {E : Type} [DecidableEq E] {u v : Finset E → ℕ}

theorem select (hu : RankAxioms u) (A : Finset E) : ∃ B, B ⊆ A ∧ B.card ≤ u A ∧ u B = u A := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,subset_rfl,by simp,rfl⟩
  | @insert i A hi ih =>
    obtain ⟨B,hB,hc,he⟩ := ih
    by_cases h : u (insert i A) = u A
    · exact ⟨B,hB.trans (subset_insert _ _),hc.trans_eq h.symm,he.trans h.symm⟩
    have h₁ := hu.mono (subset_insert i A)
    have h₂ := gain_le hu i A
    have hl : u (insert i B) ≠ u B := fun e ↦ h (dependent_mono hu e hB)
    have hb := hu.mono (subset_insert i B)
    have ht := hu.mono (insert_subset_insert i hB)
    have hsize := card_insert_le i B
    exact ⟨insert i B,insert_subset_insert _ hB,by omega,by omega⟩

variable [Fintype E]

theorem determine (hu : RankAxioms u) (hv : RankAxioms v)
    (ub : u univ ≤ k) (vb : v univ ≤ k) (h : RanksThrough u v k) : u = v := by
  funext A
  obtain ⟨B,hb,hc,he⟩ := select hu A
  obtain ⟨C,hc',hd,hf⟩ := select hv A
  rw [← he,h B (hc.trans ((hu.mono (subset_univ _)).trans ub))]
  apply le_antisymm (hv.mono hb)
  rw [← hf,← h C (hd.trans ((hv.mono (subset_univ _)).trans vb)),←
    h B (hc.trans ((hu.mono (subset_univ _)).trans ub)),he]
  exact hu.mono hc'

end
namespace Experiment
variable {O : Type} [CommRing O] {g : Integral O} {z : O} {J K : Type} [Fintype J] [Fintype K]
  (a : Experiment g J r) (p : Laws g z)

def part (S : Finset (Fin n)) (j : J) : Option S → O
  | none => 1
  | some i => a.sample i * a.covariance j i

def localized (S : Finset (Fin n)) :=
  Real.sqrt (p.val (blocks (fun j ↦ leftDiag (a.part S j) ())))

theorem localized_reading (S : Finset (Fin n)) : a.localized p S = observe S r := by
  rw [localized,p.diagonal_price,observe,← a.frequency,Multiset.map_map]
  change (∑ j, Real.sqrt (∑ i, g.val (a.part S j i))) =
    ∑ j, blockValue S (Real.exp (-2)) (a.first j)
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Fintype.sum_option,blockValue]
  simp only [part,g.one,g.mul,a.sample_order,a.order,pow_add]
  rw [← Finset.sum_attach S]
  rfl

theorem hierarchy (b : Experiment g K s) (hr : RankAxioms r) (hl : Loopless r)
    (hs : RankAxioms s) (ht : Loopless s)
    (h : ∀ S : Finset (Fin n), S.card ≤ k → a.localized p S = b.localized p S) :
    RanksThrough r s (k+1) := by
  apply observed_shift hr hl hs ht
  intro S hS
  rw [← a.localized_reading p,← b.localized_reading p]
  exact h S hS

theorem sufficient (b : Experiment g K s) (hr : RankAxioms r) (hl : Loopless r)
    (hs : RankAxioms s) (ht : Loopless s) (ub : r univ ≤ k+1) (vb : s univ ≤ k+1) :
    (∀ S : Finset (Fin n), S.card ≤ k → a.localized p S = b.localized p S) ↔ r = s := by
  constructor
  · exact fun h ↦ determine hr hs ub vb (a.hierarchy p b hr hl hs ht h)
  rintro rfl S _
  rw [a.localized_reading p,b.localized_reading p]

end Experiment
end DegreeInvariants.Morse
