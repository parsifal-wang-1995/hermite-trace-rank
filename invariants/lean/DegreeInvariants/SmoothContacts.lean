module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# Contact data in a Poincaré polynomial

All the hypotheses from singularity theory are explicit. Contacts are
positive symmetric integers off the diagonal, and a unit contact can
only touch a smooth branch. The first coefficient and the row product
come from a one-variable projection. The two-variable leading form
gives the products of the pairwise minima. No choice of ordering or
labels is hidden in the reconstruction.
-/

@[expose] public section
namespace DegreeInvariants.Poincare
open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

structure Contacts (I : Type*) where
  a : I → I → ℕ
  smooth : I → Bool
  diag : ∀ i, a i i = 0
  pos : ∀ i j, i ≠ j → 0 < a i j
  sym : ∀ i j, a i j = a j i
  unit : ∀ i j, a i j = 1 → smooth i = true

namespace Contacts

def Ultra (A : Contacts I) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → min (A.a i k) (A.a j k) ≤ A.a i j

def AllSmooth (A : Contacts I) := ∀ i, A.smooth i = true

def ones (A : Contacts I) (i : I) : Finset I :=
  univ.filter (fun j ↦ A.a i j = 1)

def first (A : Contacts I) (i : I) : ℤ :=
  (if A.smooth i then 1 else 0) - (A.ones i).card

def row (A : Contacts I) (i : I) : ℕ :=
  ∏ j ∈ univ.erase i, A.a i j

def pair (A : Contacts I) (i j : I) : ℕ :=
  A.a i j * ∏ k ∈ (univ.erase i).erase j, min (A.a i k) (A.a j k)

structure Same (A B : Contacts I) : Prop where
  coefficients : A.first = B.first
  products : A.row = B.row
  pairs : A.pair = B.pair

variable {A B : Contacts I}

theorem unique_outside (hA : A.Ultra) {i j : I} (h : A.ones i = {j}) :
    A.row j = 1 := by
  have hu : ∀ k, A.a i k = 1 ↔ k = j := by
    intro k
    have := congrArg (fun J : Finset I ↦ k ∈ J) h
    simpa only [ones,mem_filter,mem_univ,true_and,mem_singleton] using Iff.of_eq this
  have hij : i ≠ j := by
    intro e
    have := (hu i).mpr e
    rw [A.diag] at this
    contradiction
  apply prod_eq_one_iff.mpr
  intro k hk
  have hkj := (mem_erase.mp hk).1
  by_cases e : i = k
  · rw [← e,A.sym]
    exact (hu j).mpr rfl
  have h' := hA i j k hij e hkj.symm
  rw [(hu j).mpr rfl] at h'
  have := (hu k).not.mpr hkj
  have := A.pos i k e
  have := A.pos j k hkj.symm
  omega

/-- A singular competitor would force precisely one unit contact in a
row of the smooth input. That partner has all contacts equal to one. -/
theorem transfer (hA : A.Ultra) (ha : A.AllSmooth)
    (hc : A.first = B.first) (hp : A.row = B.row) : B.AllSmooth := by
  intro i
  by_contra hi
  have hb : B.ones i = ∅ := by
    ext j
    simp only [ones,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    exact fun e ↦ hi (B.unit i j e)
  have hx := congrFun hc i
  simp only [first,ha i,ite_true,ite_eq_right hi,hb,card_empty,Nat.cast_zero,sub_zero] at hx
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (A.ones i).card = 1 by omega)
  have hr : B.row j = 1 := (congrFun hp j).symm.trans (unique_outside hA hj)
  have hij : i ≠ j := by
    intro e
    have H : i ∈ A.ones i := by rw [hj,e]; simp
    simp [ones,A.diag] at H
  have hu := prod_eq_one_iff.mp hr i (mem_erase.mpr ⟨hij,mem_univ _⟩)
  exact hi (B.unit i j ((B.sym i j).trans hu))

theorem strict {i j : I} (hu : A.Ultra) (h : A.a i j < B.a i j)
    (hm : ∀ l k, A.a l k ≠ B.a l k → A.a i j ≤ B.a l k) :
    A.pair i j < B.pair i j := by
  have hij : i ≠ j := by
    rintro rfl
    rw [A.diag,B.diag] at h
    exact Nat.lt_irrefl _ h
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h ?_) (Nat.mul_le_mul_left _ ?_)
  · apply prod_pos
    intro k hk
    obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
    exact lt_min (A.pos i k (mem_erase.mp hk').1.symm) (A.pos j k hkj.symm)
  apply prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _)
  intro k hk
  obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
  have ht := hu i j k hij (mem_erase.mp hk').1.symm hkj.symm
  apply le_min
  · by_cases hi : A.a i k = B.a i k
    · rw [← hi]
      exact min_le_left _ _
    exact ht.trans (hm i k hi)
  by_cases hj : A.a j k = B.a j k
  · rw [← hj]
    exact min_le_right _ _
  exact ht.trans (hm j k hj)

/-- For two ultrametrics the pairwise minima products suffice on
their own. The order of reconstruction is the least changed edge. -/
theorem recover (ha : A.Ultra) (hb : B.Ultra) (hp : A.pair = B.pair) :
    A.a = B.a := by
  classical
  by_contra h
  let P (m : ℕ) := ∃ i j, A.a i j ≠ B.a i j ∧ m = min (A.a i j) (B.a i j)
  have hex : ∃ m, P m := by
    by_contra hh
    apply h
    funext i j
    by_contra hh'
    exact hh ⟨_,i,j,hh',rfl⟩
  obtain ⟨i,j,hij,hm⟩ := Nat.find_spec hex
  have ht (l k : I) (hd : A.a l k ≠ B.a l k) :
      min (A.a i j) (B.a i j) ≤ min (A.a l k) (B.a l k) :=
    hm ▸ Nat.find_min' hex ⟨l,k,hd,rfl⟩
  rcases lt_or_gt_of_ne hij with hlt|hgt
  · have hs := strict ha hlt (fun l k hd ↦ by
      have hh := ht l k hd
      omega)
    rw [hp] at hs
    exact Nat.lt_irrefl _ hs
  have hs := strict hb hgt (fun l k hd ↦ by
    have hh := ht l k (Ne.symm hd)
    omega)
  rw [hp] at hs
  exact Nat.lt_irrefl _ hs

/-- The only geometric implication needed for the competitor is
Delgado's ultrametric lemma for smooth projections. -/
theorem smooth_case (ha : A.AllSmooth) (hu : A.Ultra)
    (hb : B.AllSmooth → B.Ultra) (data : A.Same B) :
    B.AllSmooth ∧ A.a = B.a := by
  have ht := transfer hu ha data.coefficients data.products
  exact ⟨ht,recover hu (hb ht) data.pairs⟩

end Contacts
end DegreeInvariants.Poincare
