module

public import DegreeInvariants.Midpoint

/-!
# Eliminating square roots by taking all sign choices

This is a polynomial identity over the reals, independent of the
ramification application. The product has 2^m factors. Symmetry in each
individual radical kills precisely the odd part of the expansion.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.SignProduct
open Classical

abbrev Signs (ι : Type) := ι → Bool
abbrev Choices (ι : Type) := Signs ι → ι

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def sign (s : Signs ι) (i : ι) : ℤ := if s i then -1 else 1

def product (y : ι → ℝ) : ℝ := ∏ s : Signs ι, ∑ i, (sign s i:ℝ) * y i

def multiplicity (f : Choices ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun s => f s = i).card

def unitSign (f : Choices ι) : ℤ := ∏ s, sign s (f s)

theorem sign_abs (f : Choices ι) : (unitSign f).natAbs = 1 := by
  suffices h : ∀ s : Finset (Signs ι), (∏ x ∈ s, sign x (f x)).natAbs = 1 from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha,Int.natAbs_mul,ih,mul_one]
    unfold sign
    split <;> rfl

theorem powers {R : Type*} [CommMonoid R] (f : Choices ι) (x : ι → R) :
    (∏ i, x i ^ multiplicity f i) = ∏ s, x (f s) := by
  simpa only [Finset.prod_const,multiplicity] using Finset.prod_fiberwise' Finset.univ f x

def monomial (f : Choices ι) (y : ι → ℝ) : ℝ :=
  (unitSign f:ℝ) * ∏ i, y i ^ multiplicity f i

theorem expand (y : ι → ℝ) : product y = ∑ f : Choices ι, monomial f y := by
  rw [product,Fintype.prod_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [monomial,powers,unitSign,Finset.prod_mul_distrib,Int.cast_prod]

private def change (j : ι) (y : ι → ℝ) (i : ι) := if i = j then -y i else y i

private theorem flip (j : ι) (y : ι → ℝ) : product (change j y) = product y := by
  let σ := fun (s : Signs ι) (i : ι) => if i = j then !(s i) else s i
  have self : Function.Involutive σ := by
    intro s
    funext i
    by_cases h : i = j <;> simp [σ,h]
  exact Fintype.prod_equiv (Function.Involutive.toPerm σ self) _ _ (fun s =>
    Finset.sum_congr rfl fun i _ => by
      change _ = (sign (σ s) i:ℝ) * _
      by_cases h : i = j
      · subst i
        cases e : s j <;> simp [sign,σ,e,change]
      · simp [sign,σ,h,change])

private theorem reflected (j : ι) (f : Choices ι) (y : ι → ℝ) :
    monomial f (change j y) =
      if Even (multiplicity f j) then monomial f y else -monomial f y := by
  have h : ∀ i, change j y i ^ multiplicity f i =
      (if i = j then (-1:ℝ) ^ multiplicity f j else 1) * y i ^ multiplicity f i := by
    intro i
    by_cases he : i = j
    · subst i
      simp [change,← mul_pow]
    · simp [change,he]
  unfold monomial
  simp_rw [h, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ j)]
  split
  next h => simp [h.neg_pow]
  next h => simp [(Nat.not_even_iff_odd.mp h).neg_pow]

private theorem select_even (s : Finset ι) (y : ι → ℝ) :
    product y = ∑ f : Choices ι, if ∀ i ∈ s, Even (multiplicity f i) then monomial f y else 0 := by
  induction s using Finset.induction_on generalizing y with
  | empty => simp [expand]
  | insert j s _ ih =>
    have eq : product y + product (change j y) = 2 *
        ∑ f : Choices ι, if ∀ i ∈ insert j s, Even (multiplicity f i) then monomial f y else 0 := by
      rw [ih y,ih (change j y),← Finset.sum_add_distrib,Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [reflected,Finset.forall_mem_insert]
      split_ifs <;> grind
    rw [flip] at eq
    linarith

theorem even_part (y : ι → ℝ) :
    product y = ∑ f : Choices ι, if ∀ i, Even (multiplicity f i) then monomial f y else 0 := by
  simpa only [Finset.mem_univ,forall_true_left] using select_even Finset.univ y

end DegreeInvariants.SignProduct
