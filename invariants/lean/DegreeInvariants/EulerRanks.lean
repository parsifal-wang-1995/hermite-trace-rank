module

public import DegreeInvariants.EulerCode
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Euler integration on a general projective flag

On flag layer j, the common zero set indexed by A has Euler
characteristic 1 if r(A) ≤ j and 0 otherwise. This geometric input
determines all integer weights, by Boolean inversion. We prove
that the single signed midpoint integral of the resulting family
is equivalent to the joint rank polynomial, in both directions.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Overlap
open MvPolynomial Finset

variable {I E F R : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] [CommRing R] {h D : ℕ}
    {r : Finset E → ℕ} {s : Finset F → ℕ}

abbrev Level (h : ℕ) := Fin (h+1)

def strata (I : Type) (h : ℕ) (r : Finset E → ℕ) : Data I (Level h) E :=
  fun _ p ↦ change undo (fun A ↦ if r A ≤ p.val then 1 else 0)

omit [Fintype I] [DecidableEq I] in
theorem cumulative (i : I) (p : Level h) (r : Finset E → ℕ) (A : Finset E) :
    intersectionsAt (strata I h r) i p A = if r A ≤ p.val then 1 else 0 := by
  rw [intersectionsAt,strata,compose,zeta_undo,unchanged]

omit [Fintype I] [DecidableEq I] in
theorem strata_unique {w : Data I (Level h) E}
    (hw : ∀ i p A, (∑ B : Finset E with A ⊆ B, w i p B) =
      if r A ≤ p.val then 1 else 0) :
    w = strata I h r := by
  funext i p
  have h' : change zeta (w i p) = fun A ↦ if r A ≤ p.val then 1 else 0 :=
    funext fun A ↦ (intersection_form _ _).trans (hw i p A)
  rw [strata,← h',compose,undo_zeta,unchanged]

def step (h : ℕ) (x : R) (j : ℕ) := x^j - if j < h then x^(j+1) else 0

theorem step_sum (x : R) {k : ℕ} (hk : k ≤ h) :
    ∑ j : Level h, step h x j.val * (if k ≤ j.val then 1 else 0) = x^k := by
  let f := fun j ↦ if j ≤ h then x^(max k j) else 0
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ step h x j * (if k ≤ j then 1 else 0))]
  have he : f 0 - f (h+1) = x^k := by simp [f]
  rw [← he,← sum_range_sub']
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  unfold f step
  by_cases h₁ : k ≤ j
  · simp [h₁,max_eq_right (by omega : k ≤ j+1),hj',
      show j+1 ≤ h ↔ j < h from Iff.rfl]
  simp [h₁,show j < h by omega,show j+1 ≤ h by omega,hj',max_eq_left
    (by omega : j ≤ k),max_eq_left (by omega : j+1 ≤ k)]

def cut (x : Finset I → R) (r : Finset E → ℕ) (p : I → Level h) : R :=
  mix x (fun i A ↦ if r A ≤ (p i).val then 1 else 0)

theorem cut_eq (r : Finset E → ℕ) (x : Finset I → R) (p : I → Level h) :
    cut x r p = aeval (change (transpose zeta) x) (layer (strata I h r) p) := by
  rw [← layer_intersections,lift_mix,cut]
  simp [cumulative]

theorem cut_recovery (hr : ∀ A, r A ≤ h) (x : Finset I → R) (y : I → R) :
    (∑ p : I → Level h, cut x r p * ∏ i, step h (y i) (p i).val) =
      aeval (Sum.elim x y) (poly I r) := by
  rw [overlap_eval]
  simp only [cut,mix,sum_mul,mul_assoc,← prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← mul_sum]
  congr 1
  conv => rhs; arg 2; ext i; rw [← step_sum (y i) (hr (A i))]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  exact prod_congr rfl fun i _ ↦ mul_comm _ _

theorem cut_congr (he : poly I r = poly I s) (x : Finset I → R) (p : I → Level h) :
    cut x r p = cut x s p := by
  obtain ⟨e,ha⟩ := poly_iff.mp he
  refine Fintype.sum_equiv e _ _ fun A ↦ ?_
  obtain ⟨⟨σ,hσ⟩,hr⟩ := ha A
  congr 1
  · apply Fintype.prod_equiv σ
    intro b
    have heq : label A b = label (e A) (σ b) := by ext i; simp [hσ]
    rw [heq]
  simp [hr]

def eulerValue (pos : Bin I (Level h) ↪ Fin D) (r : Finset E → ℕ) :=
  value pos (strata I h r)

theorem euler_iff_overlap (pos : Bin I (Level h) ↪ Fin D) (hd : 0 < D)
    (hr : ∀ A, r A ≤ h) (hs : ∀ B, s B ≤ h) :
    eulerValue pos r = eulerValue pos s ↔ poly I r = poly I s := by
  rw [eulerValue,eulerValue,packed_iff hd]
  constructor
  · intro he
    let x : Finset I → MvPolynomial (Vars I) ℤ := fun j ↦ X (.inl j)
    let y : I → MvPolynomial (Vars I) ℤ := fun i ↦ X (.inr i)
    have ht : Sum.elim x y = X := by funext i; cases i <;> rfl
    have ha := cut_recovery hr x y
    have hb := cut_recovery hs x y
    erw [ht,aeval_X_left_apply] at ha hb
    rw [← ha,← hb]
    apply sum_congr rfl
    intro p _
    rw [cut_eq,cut_eq,he]
  intro he
  funext p
  have ha := cut_congr he
    (change (transpose undo) (X : Finset I → MvPolynomial (Finset I) ℤ)) p
  rw [cut_eq,cut_eq,compose,transpose_multiply,undo_zeta,transpose_delta,unchanged] at ha
  erw [aeval_X_left_apply,aeval_X_left_apply] at ha
  exact ha

end DegreeInvariants.Overlap
