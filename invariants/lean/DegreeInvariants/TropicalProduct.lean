module

public import DegreeInvariants.CornerRank

/-!
# Product bound for different supports

A difference of two coordinate vectors is determined by deleting
one coordinate on the support. Doing this in all n factors proves
the product bound without a discrete mixed-volume inequality.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Tropical.Cells
open Finset Module

variable {J I P V K : Type} [Field K] [DecidableEq J]

def replaceFactor (b j a : J) : K :=
  (if j = a then 1 else 0) - (if j = b then 1 else 0)

private theorem restore (S : Finset J) (b j : J) (hb : b ∈ S)
    {x : J → K} (h : ∑ i ∈ S, x i = 0) (hn : j ∉ S → x j = 0) :
    ∑ a : ↥(S.erase b), replaceFactor b j a * x a = x j := by
  change ∑ a ∈ (S.erase b).attach, replaceFactor b j a.val * x a.val = _
  rw [sum_attach (S.erase b) (fun a ↦ replaceFactor b j a * x a)]
  have eq (a : J) : replaceFactor b j a * x a =
      (if j = a then x a else 0) - (if j = b then x a else 0) := by
    simp [replaceFactor,sub_mul,ite_mul]
  simp_rw [eq]
  rw [sum_sub_distrib,sum_ite_eq]
  by_cases hj : j = b
  · subst j
    simp only [ite_true,notMem_erase,ite_false,zero_sub]
    have hh := (sum_erase_add _ x hb).trans h
    exact neg_eq_of_add_eq_zero_right hh
  simp only [hj,ite_false,sum_const_zero,sub_zero]
  by_cases he : j ∈ S
  · simp [he,hj]
  simp [he,hn he]

variable [AddCommGroup V] [Module ℝ V] (s : Cells I J P V)

theorem restore_edge (K : Type) [Field K] (S : Finset J) (p : P) (i : I) (b j : J)
    (hb : b ∈ S) (hl : s.left p i ∈ S) (hr : s.right p i ∈ S) :
    ∑ a : ↥(S.erase b), replaceFactor b j a * s.edges K p i a = s.edges K p i j := by
  apply restore S b j hb
  · simp [edges,sum_sub_distrib,hl,hr]
  intro he
  have h₁ : j ≠ s.left p i := fun e ↦ he (e ▸ hl)
  have h₂ : j ≠ s.right p i := fun e ↦ he (e ▸ hr)
  simp [edges,h₁,h₂]

variable [Fintype I] [Fintype P]

omit [Fintype P] in
/-- Reconstruct the full entry as a linear combination of those
with one prescribed term per support omitted. -/
theorem reconstruct (K : Type) [Field K] (S : I → Finset J) (b : I → J)
    (hb : ∀ i, b i ∈ S i) (hl : ∀ p i, s.left p i ∈ S i) (hr : ∀ p i, s.right p i ∈ S i)
    (p : P) (w : I → J) [DecidableEq I] :
    product (s.edges K) p w =
    ∑ a : ∀ i, ↥((S i).erase (b i)),
      (∏ i, (replaceFactor (b i) (w i) (a i) : K)) *
      product (s.edges K) p (fun i ↦ a i) := by
  let F (i : I) (a : ↥((S i).erase (b i))) :=
    replaceFactor (b i) (w i) a * s.edges K p i a
  have e : product (s.edges K) p w = ∏ i, ∑ a, F i a := by
    refine prod_congr rfl fun i _ ↦ ?_
    exact (s.restore_edge _ _ _ _ _ _ (hb i) (hl p i) (hr p i)).symm
  rw [e,Fintype.prod_sum]
  simp only [F,product,prod_mul_distrib]

theorem product_bound (S : I → Finset J)
    (hl : ∀ p i, s.left p i ∈ S i) (hr : ∀ p i, s.right p i ∈ S i) :
    Fintype.card P ≤ ∏ i, ((S i).card-1) := by
  classical
  cases isEmpty_or_nonempty P with
  | inl h => simp
  | inr h =>
    let b := s.left h.some
    have hb : ∀ i, b i ∈ S i := hl _
    let D i := ↥((S i).erase (b i))
    let f (p : P) (a : ∀ i, D i) := product (s.edges ℚ) p (fun i ↦ a i)
    have he : LinearIndependent ℚ f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp (s.edge_independence ℚ)
      funext w
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
      simp_rw [s.reconstruct ℚ S b hb hl hr _ w,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have ht := congrFun hc a
      rw [Finset.sum_apply] at ht
      simp only [Pi.smul_apply,Pi.zero_apply,smul_eq_mul,f] at ht
      rw [← mul_zero (∏ i, (replaceFactor (b i) (w i) (a i) : ℚ)),← ht,Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ac_rfl
    have hd := he.fintype_card_le_finrank
    rw [finrank_pi,Fintype.card_pi] at hd
    simpa only [D,Fintype.card_coe,card_erase_of_mem (hb _)] using hd

end DegreeInvariants.Tropical.Cells
