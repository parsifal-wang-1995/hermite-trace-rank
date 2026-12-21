module

public import DegreeInvariants.BinaryRecovery

/-!
# The two-step formula for the grouped determinant exponents

We expand beta of a restriction times the absolute Möbius number of
the contraction. Every nonflat has zero weight. The argument works over
any commutative ring, including a polynomial ring.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Determinant
open Finset Genus Reciprocal

variable {E R : Type} [DecidableEq E] [CommRing R]

/-- Signed subset expansion of Crapo's beta invariant. -/
def beta (R : Type) [CommRing R] (r : Finset E → ℕ) (A : Finset E) : R :=
  (-1)^r A * ∑ B ∈ A.powerset, (-1)^B.card * (r B : R)

variable [Fintype E]

def mobius (R : Type) [CommRing R] (r : Finset E → ℕ) (A : Finset E) : R :=
  (-1)^(r univ - r A) *
    ∑ T : Finset E, if A ⊆ T ∧ r T = r univ then (-1 : R)^(T.card - A.card) else 0

def grouped (r : Finset E → ℕ) (t : R) : R :=
  ∑ A : Finset E, beta R r A * mobius R r A * t^A.card

def pairValue (rank : ℕ) (t : R) (b i s j : ℕ) : R :=
  if j = rank then (-1)^rank * ((-1)^b * (i : R)) * t^b * (t-1)^(s-b) else 0

def fromPairs (r : Finset E → ℕ) (t : R) :=
  ∑ B : Finset E, ∑ T : Finset E,
    if B ⊆ T then pairValue (r univ) t B.card (r B) T.card (r T) else 0

private theorem interval (B T : Finset E) (t : R) (h : B ⊆ T) :
    ∑ A : Finset E, (if B ⊆ A ∧ A ⊆ T then t^A.card * (-1)^(T.card-A.card) else 0) =
      t^B.card * (t-1)^(T.card-B.card) := by
  have he : (t-1)^(T.card-B.card) =
      ∑ D ∈ (T \ B).powerset, t^D.card * (-1)^(T.card-B.card-D.card) := by
    have e := prod_add (fun _ : E ↦ t) (fun _ ↦ (-1:R)) (T \ B)
    simp only [prod_const,← sub_eq_add_neg] at e
    rw [← card_sdiff_of_subset h,e]
    exact sum_congr rfl fun D hD ↦ by rw [card_sdiff_of_subset (mem_powerset.mp hD)]
  rw [he,mul_sum,← sum_filter]
  refine sum_bij (fun A _ ↦ A \ B) ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨_,_,ha⟩ := mem_filter.mp hA
    exact mem_powerset.mpr (sdiff_subset_sdiff ha subset_rfl)
  · intro A hA C hC heq
    rw [← union_sdiff_of_subset (mem_filter.mp hA).2.1,heq,
        union_sdiff_of_subset (mem_filter.mp hC).2.1]
  · intro D hD
    have hd := mem_powerset.mp hD
    refine ⟨B ∪ D,mem_filter.mpr ⟨mem_univ _, subset_union_left,
      union_subset h (hd.trans sdiff_subset)⟩,?_⟩
    ext i
    have hb : i ∈ D → i ∉ B := fun hi ↦ (mem_sdiff.mp (hd hi)).2
    simp only [mem_sdiff,mem_union]
    tauto
  intro A hA
  obtain ⟨_,h₁,h₂⟩ := mem_filter.mp hA
  have hc := card_le_card h₁
  have ht := card_le_card h₂
  rw [card_sdiff_of_subset h₁,← mul_assoc,← pow_add, Nat.add_sub_of_le hc,
    show T.card - B.card - (A.card - B.card) = T.card - A.card by omega]

private def summand (r : Finset E → ℕ) (t : R) (A B T : Finset E) : R :=
  (-1)^r univ * ((-1)^B.card * (r B : R)) *
    (if B ⊆ A ∧ A ⊆ T ∧ r T = r univ then t^A.card * (-1)^(T.card-A.card) else 0)

variable {r : Finset E → ℕ}

private theorem byMiddle (hr : RankAxioms r) (t : R) (A : Finset E) :
    beta R r A * mobius R r A * t^A.card =
      ∑ B : Finset E, ∑ T : Finset E, summand r t A B T := by
  have h : A.powerset = univ.filter (fun B ↦ B ⊆ A) := by ext; simp
  have he : (-1:R)^r univ = (-1)^r A * (-1)^(r univ - r A) := by
    rw [← pow_add, Nat.add_sub_of_le (hr.mono (subset_univ _))]
  rw [beta,h,sum_filter,mobius]
  simp_rw [mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ ?_
  refine sum_congr rfl fun T _ ↦ ?_
  rw [summand,he]
  split_ifs <;> first | solve | tauto | ring

private theorem byEnds (r : Finset E → ℕ) (t : R) (B T : Finset E) :
    ∑ A : Finset E, summand r t A B T =
      if B ⊆ T then pairValue (r univ) t B.card (r B) T.card (r T) else 0 := by
  by_cases h : B ⊆ T
  · by_cases e : r T = r univ
    · simp only [summand,e,and_true,← mul_sum,ite_eq_left h,pairValue,ite_true]
      rw [interval B T t h]
      ring
    simp [summand,e,h,pairValue]
  rw [ite_eq_right h]
  refine sum_eq_zero fun A _ ↦ ?_
  have he : ¬(B ⊆ A ∧ A ⊆ T ∧ r T = r univ) := fun hh ↦ h (hh.1.trans hh.2.1)
  simp [summand,he]

theorem two_steps (hr : RankAxioms r) (t : R) :
    grouped r t = fromPairs r t := by
  unfold grouped fromPairs
  simp_rw [byMiddle hr]
  rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun T _ ↦ byEnds r t B T

end DegreeInvariants.Determinant
