module

public import DegreeInvariants.CubeHilbert

/-!
# A support bound for vanishing moments on a real cube

A nonzero weighted relation on homogeneous rows of degree j has at
least 2^(j+1) nonzero coefficients. Cut along a coordinate separating
two support points. Each half annihilates all rows of degree j-1.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Collision
open Finset Matrix

variable {I E J : Type} [DecidableEq I] {K : Type} [Field K] {f : E ≃ Finset I}
  {c : J → E} {S : Finset J} {w : J → K} {j : ℕ}

def Vanish (f : E ≃ Finset I) (c : J → E) (S : Finset J) (w : J → K) (j : ℕ) :=
  ∀ t, ∑ b ∈ S, w b * forms K (chart f) c j t b = 0

theorem two_points (hs : S.Nonempty) (hw : ∀ b ∈ S, w b ≠ 0) (h : Vanish f c S w j) :
    1 < S.card := by
  obtain ⟨b,hb⟩ := hs
  by_contra! he
  have hv := h (fun _ ↦ none)
  rw [sum_eq_single_of_mem b hb (fun a ha hne ↦ (hne (card_le_one.mp he a ha b hb)).elim)] at hv
  have hn : forms K (chart f) c j (fun _ ↦ none) b ≠ 0 := by
    rw [forms,of_apply,prod_ne_zero_iff]
    exact fun i _ ↦ sgn_ne _ _ _
  exact (mul_ne_zero (hw b hb) hn) hv

theorem split_coordinate [CharZero K] (h : Vanish f c S w (j+1)) (i : I) :
    Vanish f c (S.filter fun b ↦ i ∈ f (c b)) w j ∧
    Vanish f c (S.filter fun b ↦ i ∉ f (c b)) w j := by
  have pair (t : Fin j → Option I) :
      (∑ b ∈ S.filter (fun b ↦ i ∈ f (c b)), w b * forms K (chart f) c j t b) = 0 ∧
      (∑ b ∈ S.filter (fun b ↦ i ∉ f (c b)), w b * forms K (chart f) c j t b) = 0 := by
    let v (b) := w b * forms K (chart f) c j t b
    let P (b) := i ∈ f (c b)
    have first (a : Option I) : ∑ b ∈ S, sgn K (chart f (c b)) a * v b = 0 := by
      refine Eq.trans ?_ (h (Fin.cons a t))
      apply sum_congr rfl
      intro b _
      simp only [v,forms,of_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
      ring
    have rest : ∑ b ∈ S, v b = 0 := by
      simpa only [sgn,chart,none_out,ite_false,one_mul] using first none
    have signs : ∑ b ∈ S, (if P b then -v b else v b) = 0 := by
      simpa [sgn,chart,some_mem,P,ite_mul] using first (some i)
    have h₁ : (∑ b ∈ S.filter P, v b) + ∑ b ∈ S.filter (fun b ↦ ¬P b), v b = 0 :=
      (sum_filter_add_sum_filter_not S P _).trans rest
    have h₂ : -(∑ b ∈ S.filter P, v b) + ∑ b ∈ S.filter (fun b ↦ ¬P b), v b = 0 := by
      rw [← sum_neg_distrib,sum_filter,sum_filter,← sum_add_distrib]
      refine Eq.trans ?_ signs
      exact sum_congr rfl fun b _ ↦ by by_cases hb : i ∈ f (c b) <;> simp [P,hb]
    change (∑ b ∈ S.filter P, v b) = 0 ∧ (∑ b ∈ S.filter (fun b ↦ ¬P b), v b) = 0
    constructor
    · linear_combination h₁/2 - h₂/2
    linear_combination h₁/2 + h₂/2
  exact ⟨fun t ↦ (pair t).1,fun t ↦ (pair t).2⟩

theorem moment_support [CharZero K] (hc : Function.Injective c) (hs : S.Nonempty)
    (hw : ∀ b ∈ S, w b ≠ 0) (h : Vanish f c S w j) : 2^(j+1) ≤ S.card := by
  induction j generalizing S with
  | zero => exact two_points hs hw h
  | succ j ih =>
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (two_points hs hw h)
    have sep : ∃ i, ¬(i ∈ f (c a) ↔ i ∈ f (c b)) := by
      by_contra! h
      exact hab (hc (f.injective (Finset.ext h)))
    obtain ⟨i,hi⟩ := sep
    let P (x) := i ∈ f (c x)
    have hp : (S.filter P).Nonempty ∧ (S.filter (fun x ↦ ¬P x)).Nonempty := by
      by_cases hx : i ∈ f (c a)
      · exact ⟨⟨a,mem_filter.mpr ⟨ha,hx⟩⟩,
          ⟨b,mem_filter.mpr ⟨hb,fun he ↦ hi (iff_of_true hx he)⟩⟩⟩
      exact ⟨⟨b,mem_filter.mpr ⟨hb,by by_contra he; exact hi (iff_of_false hx he)⟩⟩,
        ⟨a,mem_filter.mpr ⟨ha,hx⟩⟩⟩
    obtain ⟨h₁,h₂⟩ := split_coordinate h i
    have h₃ := ih hp.1 (fun b he ↦ hw b (mem_filter.mp he).1) h₁
    have h₄ := ih hp.2 (fun b he ↦ hw b (mem_filter.mp he).1) h₂
    have h₅ := card_filter_add_card_filter_not (s := S) P
    rw [pow_succ]
    omega

end DegreeInvariants.Collision
