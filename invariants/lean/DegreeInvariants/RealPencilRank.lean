module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Ordinary tensor rank from an identity slice and a rotation

A rank-r algorithm first forms r scalar products of linear forms
and then applies an arbitrary linear output map. For an identity
slice this output is onto. A slice rotating a real subspace of
dimension 2q by a quarter turn forces output nullity at least q.
No additivity of ordinary tensor rank is assumed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.FiberRank
open Module LinearMap

variable {K B V U : Type} [Field K] [AddCommGroup B] [Module K B]
    [AddCommGroup V] [Module K V]

def Products (K : Type) [Field K] {B V : Type} [AddCommGroup B] [Module K B]
    [AddCommGroup V] [Module K V] (f : B → V → V) (r : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (l : J → Dual K B) (m : J → Dual K V)
     (out : (J → K) →ₗ[K] V), Fintype.card J ≤ r ∧
     ∀ b x, out (fun j ↦ l j b * m j x) = f b x

def Exact (K : Type) [Field K] {B V : Type} [AddCommGroup B] [Module K B]
    [AddCommGroup V] [Module K V] (f : B → V → V) (r : ℕ) : Prop :=
  Products K f r ∧ ∀ t, Products K f t → r ≤ t

theorem unit_lower [FiniteDimensional K V] {f : B → V → V} (b : B) (hb : ∀ x, f b x = x)
    {r : ℕ} (hr : Products K f r) : finrank K V ≤ r := by
  obtain ⟨J,_,l,m,out,hj,h⟩ := hr
  have ho : Function.Surjective out :=
    fun x ↦ ⟨_,(h b x).trans (hb x)⟩
  have ht := LinearMap.finrank_le_finrank_of_surjective ho
  rw [finrank_pi] at ht
  exact ht.trans hj

private theorem vanish {a b x y : ℝ} (e₁ : b*x - a*y = 0) (e₂ : b*y - a*(-x) = 0) :
    a*x = 0 := by
  by_cases h : a = 0
  · rw [h,zero_mul]
  have hp : 0 < b^2 + a^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have he : (b^2+a^2)*x=0 := by
    linear_combination b*e₁ + a*e₂
  rw [(mul_eq_zero.mp he).resolve_left hp.ne',mul_zero]

variable [Module ℝ B] [Module ℝ V] [AddCommGroup U] [Module ℝ U]

theorem rotation_lower {f : B → V → V} (one turn : B)
    (i : U →ₗ[ℝ] V) (hi : Function.Injective i) (J : U →ₗ[ℝ] U)
    (hJ : ∀ x, J (J x) = -x) (h₁ : ∀ x, f one x = x)
    (h₂ : ∀ x, f turn (i x) = i (J x))
    {r : ℕ} (hr : Products ℝ f r) :
    2 * finrank ℝ V + finrank ℝ U ≤ 2 * r := by
  obtain ⟨T,_,l,m,out,ht,h⟩ := hr
  let A (b : B) : V →ₗ[ℝ] (T → ℝ) := LinearMap.pi fun j ↦ l j b • m j
  have app (b : B) (x : V) : out (A b x) = f b x := h b x
  have onto : Function.Surjective out :=
    fun x ↦ ⟨_,(app one x).trans (h₁ x)⟩
  let D := (A turn).comp i - (A one).comp (i.comp J)
  have hd (x : U) : D x ∈ out.ker := by
    rw [LinearMap.mem_ker]
    change out (A turn (i x) - A one (i (J x))) = 0
    rw [map_sub,app,app,h₂,h₁,sub_self]
  let q := D.codRestrict out.ker hd
  let pair := q.prod (q.comp J)
  have hinj : Function.Injective pair := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x e
    have e₁ : D x = 0 := congrArg (fun y ↦ y.1.val) e
    have e₂ : D (J x) = 0 := congrArg (fun y ↦ y.2.val) e
    have hx : A one (i x) = 0 := by
      funext j
      apply vanish (b := l j turn) (y := m j (i (J x)))
      · exact congrFun e₁ j
      have hz : l j turn * m j (i (J x)) - l j one * m j (i (J (J x))) = 0 :=
        congrFun e₂ j
      rwa [hJ,map_neg,map_neg] at hz
    apply hi
    rw [map_zero,← h₁ (i x),← app,hx,map_zero]
  have hdim := LinearMap.finrank_le_finrank_of_injective (f := pair) hinj
  rw [Module.finrank_prod] at hdim
  have hc := out.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_pi] at hc
  omega

end DegreeInvariants.FiberRank
