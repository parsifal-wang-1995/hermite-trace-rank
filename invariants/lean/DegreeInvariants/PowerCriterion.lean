module

public import DegreeInvariants.GridDegree

/-!
# Exactly which two powers recover labelled matroids?

Universality on simple rational rank-three configurations is already
equivalent to universality on finite loopless matroids. The arithmetic
condition is that the smaller power does not divide the larger one.
The geometric interpretation of twoCosts is Theorem A of reciprocal.tex.
-/

@[expose] public section
namespace DegreeInvariants.Reciprocal
open Genus Finset

def Separates (a b : ℕ) : Prop :=
  ∀ (P : Type) [Fintype P] [DecidableEq P] (r s : Finset P → ℕ),
    RankAxioms r → Loopless r → RankAxioms s → Loopless s →
    twoCosts a b r = twoCosts a b s → r = s

def SeparatesPlanes (a b : ℕ) : Prop :=
  ∀ (P : Type) [Fintype P] [DecidableEq P] (u v : P → Fin 3 → ℚ),
    SimpleColumns u → SimpleColumns v →
    rationalRank u univ = 3 → rationalRank v univ = 3 →
    twoCosts a b (rationalRank u) = twoCosts a b (rationalRank v) →
    rationalRank u = rationalRank v

theorem separation_specializes {a b : ℕ} (hs : Separates a b) : SeparatesPlanes a b := by
  intro P _ _ u v hu hv _ _
  exact hs P _ _ (rational_axioms u) (fun x ↦ single_rank (hu.1 x))
    (rational_axioms v) (fun x ↦ single_rank (hv.1 x))

theorem grid_failure (a q : ℕ) (hq : 2 ≤ q) : ¬ SeparatesPlanes a (a*q) := by
  open Grid in
    have hs : SimpleColumns (v (q := q) ∘ swap) :=
      ⟨fun x ↦ (simple q).1 (swap x),
        fun x y c he ↦ swap.injective ((simple q).2 _ _ c he)⟩
  have hv : rationalRank (Grid.v (q := q) ∘ Grid.swap) univ = 3 := by
    rw [rational_map,Equiv.finsetCongr_apply,map_univ_equiv]
    exact Grid.rank_three (by omega)
  exact fun h ↦ Grid.different hq (h (Grid.Point q) Grid.v _ (Grid.simple q) hs
    (Grid.rank_three (by omega)) hv (Grid.identical hq a))

theorem power_criterion {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    (Separates a b ↔ ¬ a ∣ b) ∧ (SeparatesPlanes a b ↔ ¬ a ∣ b) := by
  have ht : ¬ a ∣ b → Separates a b := by
    intro hn P _ _ r s hr hl hs hk
    exact (two_power_recovery hr hl hs hk ha hab hn).mp
  have hp : SeparatesPlanes a b → ¬ a ∣ b := by
    rintro h ⟨q,rfl⟩
    have hq : 2 ≤ q := by
      by_contra! hn
      exact hab.not_ge ((Nat.mul_le_mul_left a (show q ≤ 1 by omega)).trans_eq (mul_one _))
    exact grid_failure a q hq h
  exact ⟨⟨hp ∘ separation_specializes,ht⟩,⟨hp,separation_specializes ∘ ht⟩⟩

end DegreeInvariants.Reciprocal
