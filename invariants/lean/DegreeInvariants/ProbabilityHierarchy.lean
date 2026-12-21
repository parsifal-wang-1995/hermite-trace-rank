module

public import DegreeInvariants.TailDigits

/-!
# Probability form of the three-site restriction hierarchy

At every level k and for any integral matrices, equality of the
random-modulus numbers is equivalent to equality of the midpoint
values. The numerical definitions start directly at determinants.
The interpretation as Haar probabilities is the Smith calculation
in the paper.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.RandomModulus
open Finset Restriction

variable {q : ℕ} {J : Type*} {w v : Finset J → ℝ}

/-- The probability on S alone determines the full-column minor
weight on S, even when that weight is zero. -/
theorem reading_weight (hq : 2 ≤ q) (hw : Discrete q w) (hv : Discrete q v)
    {S : Finset J} (h : reading hq hw S = reading hq hv S) : w S = v S := by
  obtain ⟨B,n,hB,H⟩ := final_index hq hw S
  obtain ⟨C,m,hC,G⟩ := final_index hq hv S
  have he : B.card = C.card :=
    (denominator hq hw hB C.card).mp (by rw [h]; exact (denominator hq hv hC _).mpr rfl)
  by_cases hb : B.card = S.card
  · have h1 := eq_of_subset_of_card_le hB.1 hb.ge
    have h2 := eq_of_subset_of_card_le hC.1 (he.symm.trans hb).ge
    have ht := (reading_iff_index hq hw hv S).mp h (n+m)
    rw [H _ (Nat.le_add_right _ _),G _ (Nat.le_add_left _ _),h1,h2] at ht
    have : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    exact mul_right_cancel₀ (by positivity) ht
  have hw0 : w S = 0 := le_antisymm (not_lt.mp fun hs ↦ hb
    (le_antisymm (card_le_card hB.1) (hB.2.2 S Subset.rfl hs))) (hw.nonneg _)
  have hv0 : v S = 0 := le_antisymm (not_lt.mp fun hs ↦ hb
    (he.trans (le_antisymm (card_le_card hC.1) (hC.2.2 S Subset.rfl hs)))) (hv.nonneg _)
  exact hw0.trans hv0.symm

theorem reading_congr (hq : 2 ≤ q) (hw : Discrete q w) (hv : Discrete q v)
    {S : Finset J} (h : ∀ A ⊆ S, w A = v A) : reading hq hw S = reading hq hv S := by
  rw [reading_iff_index]
  intro i
  unfold index
  refine sup'_congr _ rfl ?_
  exact fun A ha ↦ by rw [h A (mem_powerset.mp ha)]

theorem probabilities_iff (hq : 2 ≤ q) (hw : Discrete q w) (hv : Discrete q v) (k : ℕ) :
    (∀ S : Finset J, S.card ≤ k → reading hq hw S = reading hq hv S) ↔
    (∀ S : Finset J, S.card ≤ k → w S = v S) :=
  ⟨fun h S hs ↦ reading_weight hq hw hv (h S hs),
    fun h _ hs ↦ reading_congr hq hw hv (fun A ha ↦ h A ((card_le_card ha).trans hs))⟩

variable [DecidableEq J] {O I H : Type*} [CommRing O] [Fintype I] [Nonempty I]
    [Fintype H] [Nonempty H] {g : Gauge O ℝ}

def IntegralGauge (q : ℕ) (g : Gauge O ℝ) : Prop :=
  ∀ x, g.val x ≠ 0 → ∃ n : ℕ, g.val x * (q:ℝ)^n = 1

theorem discrete_weight (hg : IntegralGauge q g) (U : Matrix I J O) :
    Discrete q (weight g U) := by
  classical
  refine ⟨weight_valid _ _,fun S hn ↦ ?_⟩
  obtain ⟨f,_,hf⟩ := exists_mem_eq_sup' univ_nonempty (minorValue g U S)
  change weight g U S = minorValue g U S f at hf
  rw [hf] at hn ⊢
  exact hg _ hn

def matrixProb (hq : 2 ≤ q) (hg : IntegralGauge q g) (U : Matrix I J O)
    (S : Finset J) : ℚ := reading hq (discrete_weight hg U) S

theorem probability_hierarchy (hq : 2 ≤ q) (hg : IntegralGauge q g)
    (U : Matrix I J O) (V : Matrix H J O) (k : ℕ) :
    (∀ S : Finset J, S.card ≤ k → matrixProb hq hg U S = matrixProb hq hg V S) ↔
    (∀ S, S.Nonempty → S.card ≤ k →
      midpointValue (weight g U) S = midpointValue (weight g V) S) := by
  rw [exact_matrix_hierarchy]
  exact probabilities_iff hq (discrete_weight hg U) (discrete_weight hg V) k

theorem probability_degree (hq : 2 ≤ q) (hg : IntegralGauge q g)
    (U : Matrix I J O) (S : Finset J) (h : 0 < weight g U S) (r : ℕ) :
    PrimeToDen q (matrixProb hq hg U S) (rep q r) ↔ S.card = r :=
  denominator hq (discrete_weight hg U) ⟨Subset.rfl,h,fun _ ha _ ↦ card_le_card ha⟩ r

end DegreeInvariants.RandomModulus
