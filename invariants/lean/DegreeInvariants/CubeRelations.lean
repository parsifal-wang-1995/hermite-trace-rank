module

public import DegreeInvariants.CubeDefect

/-!
# Linear dependence of four projective signs

In the chart with the anchor at zero, the nonconstant rows of a
linear relation are precisely relations on three difference vectors.
With distinct vertices, no coefficient can vanish.
-/

@[expose] public section
namespace DegreeInvariants.Collision
open Finset Matrix
open scoped symmDiff

variable {I E : Type} [DecidableEq I] {K : Type} [Field K] {A B C : Finset I}

theorem fourth_of_relation (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hab : A ≠ B) (hac : A ≠ C) (hbc : B ≠ C) {a b c : K}
    (hn : ¬(a = 0 ∧ b = 0 ∧ c = 0))
    (h : ∀ i, a*bit K A i + b*bit K B i + c*bit K C i = 0) : Fourth K A B C := by
  have ez : c ≠ 0 := by
    rintro rfl
    have e := pair_independent K ha hb hab (a := a) (b := b) (fun i ↦ by simpa using h i)
    exact hn ⟨e.1,e.2,rfl⟩
  have ea : a ≠ 0 := by
    rintro rfl
    exact ez (pair_independent K hb hc hbc (a := b) (b := c) (fun i ↦ by simpa using h i)).2
  have eb : b ≠ 0 := by
    rintro rfl
    exact ez (pair_independent K ha hc hac (a := a) (b := c) (fun i ↦ by simpa using h i)).2
  refine ⟨-a/c,-b/c,div_ne_zero (neg_ne_zero.mpr ea) ez,div_ne_zero (neg_ne_zero.mpr eb) ez,?_,?_⟩
  · obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext hab)
    rw [← add_div,Ne,div_eq_iff ez]
    intro e
    have t := h i
    by_cases ai : i ∈ A <;> by_cases bi : i ∈ B <;> by_cases ci : i ∈ C <;>
      simp [bit,ai,bi,ci] at hi t <;> simp at e <;> grind
  intro i
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff ez]
  linear_combination h i

theorem rect_injective (f : E ≃ Finset I) {a b c d : E}
    (h : Rect K (f a) (f b) (f c) (f d)) :
    Function.Injective ![a,b,c,d] := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨e₁,e₂,e₃⟩ := fourth_distinct K ⟨h₁,h₂,h₃,_,h₄⟩ h₄
  have hab : a ≠ b := by rintro rfl; simp at h₁
  have hac : a ≠ c := by rintro rfl; simp at h₂
  have had : a ≠ d := fun he ↦ e₁ (Finset.symmDiff_eq_empty.mpr (congrArg f he))
  have hbc : b ≠ c := fun he ↦ h₃ (symmDiff_right_inj.mpr (congrArg f he))
  have hdb : d ≠ b := fun he ↦ e₂ (symmDiff_right_inj.mpr (congrArg f he))
  have hdc : d ≠ c := fun he ↦ e₃ (symmDiff_right_inj.mpr (congrArg f he))
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hab,hac,had,hbc,hdb,hdc,Ne.symm hab,
    Ne.symm hac,Ne.symm had,Ne.symm hbc,Ne.symm hdb,Ne.symm hdc]

theorem sign_bit (K : Type) [Field K] (A B : Finset I) (i : I) :
    sgn K A i * sgn K B i = 1 - 2*bit K (A ∆ B) i := by
  rw [← sgn_diff]
  by_cases h : i ∈ A ∆ B <;> simp only [sgn,bit,h,ite_false,ite_true] <;> ring

theorem relation_iff [CharZero K] (f : E ≃ Finset I) (c : Fin 4 → E) (w : Fin 4 → K) :
    (∀ t, ∑ b, w b * forms K (chart f) c 1 t b = 0) ↔
    w 0 + w 1 + w 2 + w 3 = 0 ∧ ∀ i, w 1 * bit K (f (c 0) ∆ f (c 1)) i +
      w 2 * bit K (f (c 0) ∆ f (c 2)) i + w 3 * bit K (f (c 0) ∆ f (c 3)) i = 0 := by
  let H (i) := w 0 * sgn K (chart f (c 0)) i + w 1 * sgn K (chart f (c 1)) i +
              w 2 * sgn K (chart f (c 2)) i + w 3 * sgn K (chart f (c 3)) i
  have e : (∀ t, ∑ b, w b * forms K (chart f) c 1 t b = 0) ↔ ∀ i, H i = 0 := by
    simp only [forms,of_apply,Fin.sum_univ_four,Fin.prod_univ_succ,Finset.univ_eq_empty,
      prod_empty,mul_one]
    exact ⟨fun h i ↦ h (fun _ ↦ i),fun h t ↦ h (t 0)⟩
  have zero : H none = w 0 + w 1 + w 2 + w 3 := by simp [H,sgn,chart]
  have value (i : I) :
      sgn K (f (c 0)) i * H (some i) = H none -
      2 * (w 1 * bit K (f (c 0) ∆ f (c 1)) i + w 2 * bit K (f (c 0) ∆ f (c 2)) i +
        w 3 * bit K (f (c 0) ∆ f (c 3)) i) := by
    have step (b) : sgn K (f (c 0)) i * (w b * sgn K (chart f (c b)) (some i)) =
        w b * (1 - 2*bit K (f (c 0) ∆ f (c b)) i) := by
      rw [mul_left_comm,← sign_bit]
      simp [chart,sgn]
    rw [zero]
    unfold H
    rw [mul_add,mul_add,mul_add,step,step,step,step,symmDiff_self]
    rw [show bit K (⊥ : Finset I) i = 0 by simp [bit]]
    ring
  rw [e,← zero]
  constructor
  · intro h
    refine ⟨h none,fun i ↦ ?_⟩
    have he := value i
    rw [h,h,mul_zero,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left (by norm_num)
  rintro ⟨h₀,h⟩ (_|i)
  · exact h₀
  apply (mul_eq_zero.mp (value i |>.trans (by rw [h₀,h,mul_zero,sub_zero]))).resolve_left
  exact sgn_ne _ _ _

end DegreeInvariants.Collision
