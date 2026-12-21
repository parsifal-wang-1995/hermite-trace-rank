module

public import DegreeInvariants.ProbeOutcome
public import DegreeInvariants.ExactPrice

/-!
# Degrees and the three-site hierarchy

The restriction measurement is the true infimum formula for the
minor data q^(|S|-r(S)) of a matrix with a private identity block.
For unlabelled data we take a multiset of tuples of sizes and degree
residues. Both equivalences are proved for abstract simple matroids.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Digits
open Genus Reconstruction Restriction Finset

variable {E F I : Type} [DecidableEq E] [DecidableEq F] {r : Finset E → ℕ}
    {s : Finset F → ℕ} {v : Finset E → ℕ} {q : ℝ} {t : ℤ}

def privateWeights (r : Finset E → ℕ) (q : ℝ) (S : Finset E) := q ^ (S.card - r S)

theorem private_valid (hr : RankAxioms r) (hq : 0 < q) (hq' : q < 1) :
    Valid (privateWeights r q) := by
  refine ⟨by simp [privateWeights],fun S ↦ pow_nonneg hq.le _,?_⟩
  intro A S ha
  have := diff_le hr ha
  exact pow_le_pow_of_le_one hq.le hq'.le (by omega)

theorem private_hierarchy (hr : RankAxioms r) (hv : RankAxioms v)
    (hq : 0 < q) (hq' : q < 1) (k : ℕ) :
    (∀ S, S.Nonempty → S.card ≤ k →
      midpointValue (privateWeights r q) S = midpointValue (privateWeights v q) S) ↔
      (∀ S : Finset E, S.card ≤ k → r S = v S) := by
  rw [midpoint_hierarchy (private_valid hr hq hq') (private_valid hv hq hq')]
  constructor
  · intro h S hS
    have he : S.card - r S = S.card - v S := pow_right_injective₀ hq hq'.ne (h S hS)
    have := hr.size S
    have := hv.size S
    omega
  intro h S hS
  rw [privateWeights,privateWeights,h _ hS]

variable [Fintype E] [Fintype F] [Fintype I] [DecidableEq I]

/-- The labelled degree tests through k give exactly the labelled
three-site restriction readings through k. -/
theorem bit_iff_midpoint (hr : RankAxioms r) (hv : RankAxioms v)
    (h₁ : simple r univ) (h₂ : simple v univ) (ht : 0 < t)
    (hq : 0 < q) (hq' : q < 1) (k : ℕ) :
    (∀ S : Finset E, S.card ≤ k → (pass t r S ↔ pass t v S)) ↔
      (∀ S, S.Nonempty → S.card ≤ k →
        midpointValue (privateWeights r q) S = midpointValue (privateWeights v q) S) :=
  (test_hierarchy hr hv h₁ h₂ ht k).trans (private_hierarchy hr hv hq hq' k).symm

abbrev Residues (I : Type) [Fintype I] := Slot I → ℕ × ℤ

def record (t : ℤ) (r : Finset E → ℕ) (A : I → Finset E) : Residues I :=
  fun j ↦ ((query A j).card,(degree t r (query A j) - 1) % t^2)

def census (I : Type) [Fintype I] [DecidableEq I] (t : ℤ) (r : Finset E → ℕ) :
    Multiset (Residues I) :=
  (univ : Finset (I → Finset E)).val.map (record t r)

def readDigit (t : ℤ) (p : Profile I) : Residues I :=
  fun j ↦ ((p j).1,(t * (((p j).1:ℤ) - ((p j).2:ℤ))) % t^2)

def restore (t : ℤ) (p : Residues I) : Profile I :=
  fun j ↦ ((p j).1,(p j).1 - ((p j).2 / t).toNat)

theorem read_census (hr : RankAxioms r) (h : simple r univ) (ht : 0 < t) :
    (observations I r).map (readDigit t) = census I t r := by
  rw [observations,census,Multiset.map_map]
  congr 1
  funext A j
  exact Prod.ext rfl (first_digit_mod hr ht.le (h.sub (subset_univ (query A j)))).symm

omit [DecidableEq I] in
theorem exact_digit (hr : RankAxioms r) (h : simple r univ) (ht : 0 < t)
    (hb : (Fintype.card E:ℤ) - r univ < t) (A : I → Finset E) :
    restore t (record t r A) = data r A := by
  funext j
  let S := query A j
  have hm := diff_le hr (subset_univ S)
  rw [card_univ] at hm
  have hl := hr.size S
  have h₀ : (0:ℤ) ≤ S.card - (r S:ℤ) := by omega
  have h₁ : (S.card:ℤ) - (r S:ℤ) < t := by omega
  have h₂ : t * ((S.card:ℤ) - r S) < t^2 := by
    rw [sq]; exact mul_lt_mul_of_pos_left h₁ ht
  change (S.card,S.card - (((degree t r S - 1) % t^2) / t).toNat) = (S.card,r S)
  rw [first_digit_mod hr ht.le (h.sub (subset_univ S)),
    Int.emod_eq_of_lt (mul_nonneg ht.le h₀) h₂,Int.mul_ediv_cancel_left _ ht.ne']
  exact Prod.ext rfl (by simp only; omega)

theorem restore_census (hr : RankAxioms r) (h : simple r univ) (ht : 0 < t)
    (hb : (Fintype.card E:ℤ) - r univ < t) :
    (census I t r).map (restore t) = observations I r := by
  rw [observations,census,Multiset.map_map]
  congr 1
  exact funext (exact_digit hr h ht hb)

/-- A single fixed integer t above the two nullities suffices.
No primality or distinctness of exponents is used. -/
theorem census_iff_joint (d : ℕ) (hr : RankAxioms r) (hs : RankAxioms s)
    (h₁ : simple r univ) (h₂ : simple s univ) (ht : 0 < t)
    (hb : (Fintype.card E:ℤ) - r univ < t) (hc : (Fintype.card F:ℤ) - s univ < t) :
    census I t r = census I t s ↔ jointValue I d r = jointValue I d s := by
  rw [joint_iff_observations]
  constructor
  · intro h
    rw [← restore_census hr h₁ ht hb,← restore_census hs h₂ ht hc,h]
  intro h
  rw [← read_census hr h₁ ht,← read_census hs h₂ ht,h]

end DegreeInvariants.Digits
