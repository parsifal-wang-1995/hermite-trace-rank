module

public import DegreeInvariants.TwoInputs
public import DegreeInvariants.WhitneyTable

/-!
# One-step separation, Conjecture 5.12 of arXiv:2402.06845

The statement uses the matroid rank axioms on a finite set and actual
multivariate integer polynomials. For every prescribed genus and every
size bound it gives a pair of larger finite matroids. The rational
geometric realization of these incidence rules is a separate result.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Genus
open Finset

/-- Finite rank-three simple connected sparse paving matroids. -/
structure Plane {P : Type} [Fintype P] [DecidableEq P] (r : Finset P → ℕ) : Prop where
  matroid : RankAxioms r
  three : r univ = 3
  simple : ∀ S, S.card ≤ 2 → r S = S.card
  spanning : ∀ S, 4 ≤ S.card → r S = 3
  connected : ∀ S T, Disjoint S T → S ∪ T = univ → S.Nonempty → T.Nonempty →
    3 < r S + r T

variable {L I J : Type} [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J]

omit [DecidableEq L] in
theorem many_points (hl : 2 ≤ Fintype.card L) (d : ℕ) :
    d + 4 < Fintype.card (Ground L d) := by
  rw [ground_card]
  have h := Nat.one_le_two_pow (n := Fintype.card L)
  exact lt_of_lt_of_le (by omega : d + 4 < 1 + 2*Fintype.card L + d)
    (Nat.le_mul_of_pos_left _ h)

theorem plane (hl : 2 ≤ Fintype.card L) (d : ℕ) (s : Bool) :
    Plane (rank (L := L) (d := d) s) := by
  refine ⟨rank_axioms s,full_rank hl s d,?_,?_,?_⟩
  · intro S h
    rw [rank_of_size s (by omega : S.card ≠ 3),min_eq_left (by omega)]
  · intro S h
    rw [rank_of_size s (by omega : S.card ≠ 3),min_eq_right (by omega)]
  intro S T hd hu hs ht
  have size := many_points hl d
  rw [← card_univ,← hu,card_union_of_disjoint hd] at size
  have low := (rank_bounds s S).1
  have low' := (rank_bounds s T).1
  have h₁ := card_pos.mpr hs
  have h₂ := card_pos.mpr ht
  by_cases h : S.card ≤ 3
  · by_cases h' : T.card ≤ 3
    · omega
    rw [rank_of_size s (by omega : T.card ≠ 3)]
    omega
  rw [rank_of_size s (by omega : S.card ≠ 3)]
  omega

/-- Any lower bound on ground-set size is allowed. -/
def Witness (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (d : ℕ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (r₀ r₁ : Finset P → ℕ),
    d < Fintype.card P ∧ Plane r₀ ∧ Plane r₁ ∧
    tutte I r₀ = tutte I r₁ ∧ tutte J r₀ ≠ tutte J r₁

theorem realize_gap {d m : ℕ} (hl : 2 ≤ Fintype.card L)
    (ht : (Fintype.card I + 1).choose 2 ≤ Fintype.card L)
    (v : Profile J) (hm : 0 < m)
    (gap : freq (rank (L := L) (d := d) false) v =
      freq (rank (L := L) (d := d) true) v + m) :
    Witness I J d := by
  let r₀ := rank (L := L) (d := d) false
  let r₁ := rank (L := L) (d := d) true
  have h₀ : Plane r₀ := plane hl d false
  have h₁ : Plane r₁ := plane hl d true
  have eq : r₀ univ = r₁ univ := h₀.three.trans h₁.three.symm
  refine ⟨Ground L d,inferInstance,inferInstance,r₀,r₁,
    lt_trans (by omega) (many_points hl d),h₀,h₁,
    (tutte_iff I h₀.matroid h₁.matroid eq).mpr (lower_genus d ht hl),?_⟩
  intro e
  have wrong := (tutte_iff J h₀.matroid h₁.matroid eq).mp e v
  change freq r₀ v = freq r₁ v + m at gap
  omega

theorem adjacent_sizes (d : ℕ) (h : 1 ≤ Fintype.card I)
    (hn : Fintype.card J = Fintype.card I + 1) :
    Witness I J d := by
  by_cases h₂ : 2 ≤ Fintype.card I
  · have hc : 2 ≤ Fintype.card (Edge J) := by
      rw [edge_count,hn,Nat.choose_succ_succ,Nat.choose_one_right]
      omega
    exact realize_gap hc (by rw [edge_count,hn]) (target J)
      (Nat.factorial_pos _) (factorial_gap d (by omega))
  · have hj : Fintype.card J = 2 := by omega
    exact realize_gap (L := J) hj.ge (by rw [← hn,hj]; decide)
      (twoTarget J) (by decide : 0 < 2) (two_gap d hj)

/-- The genus-g and genus-(g+1) Tutte polynomials in the conjecture. -/
theorem one_step (g : ℕ) (hg : 0 < g) (d : ℕ) : Witness (Fin g) (Fin (g+1)) d :=
  adjacent_sizes d (by rw [Fintype.card_fin]; omega) (by simp)

end DegreeInvariants.Genus
