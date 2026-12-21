module

public import DegreeInvariants.SymmetricRows
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Tactic.Linarith

/-!
# Transverse tropical solutions and oriented corners

At a selected point there are exactly two minimum terms in each
equation. The edge differences form a basis of the dual space,
encoded by the corresponding linear equivalence. We choose a
direction avoiding the finitely many coordinate hyperplanes.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Tropical
open Module Finset

/-- The columns J are the distinct monomial slots, with exponent
vectors viewed as linear forms A j. An omitted term can first be
given a sufficiently high weight on the finite list of points. -/
structure Cells (I J P V : Type) [AddCommGroup V] [Module ℝ V] where
  A : J → Dual ℝ V
  h : I → J → ℝ
  root : P → V
  distinct : Function.Injective root
  left : P → I → J
  right : P → I → J
  separate : ∀ p i, left p i ≠ right p i
  minimum : P → I → ℝ
  bound : ∀ p i j, minimum p i ≤ h i j + A j (root p)
  exact_min : ∀ p i j, h i j + A j (root p) = minimum p i ↔
    j = left p i ∨ j = right p i
  frame : P → V ≃ₗ[ℝ] (I → ℝ)
  edge : ∀ p v i, frame p v i = A (right p i) v - A (left p i) v

namespace Cells

variable {I J P V : Type} [AddCommGroup V] [Module ℝ V] (s : Cells I J P V)

def gap (p : P) (i : I) (j : J) := s.h i j + s.A j (s.root p) - s.minimum p i

theorem gap_nonneg (p : P) (i : I) (j : J) : 0 ≤ s.gap p i j :=
  sub_nonneg.mpr (s.bound p i j)

theorem gap_zero (p : P) (i : I) (j : J) :
    s.gap p i j = 0 ↔ j = s.left p i ∨ j = s.right p i :=
  sub_eq_zero.trans (s.exact_min p i j)

theorem diff (p q : P) (i : I) :
    s.frame p (s.root q - s.root p) i =
      s.gap q i (s.right p i) - s.gap q i (s.left p i) := by
  have ha := (s.exact_min p i _).mpr (Or.inl rfl)
  have hb := (s.exact_min p i _).mpr (Or.inr rfl)
  rw [s.edge,map_sub,map_sub]
  unfold gap
  linarith only [ha,hb]

variable [Fintype I] [Fintype P]

def axis (p : P) (i : I) := (s.frame p).symm (Pi.basisFun ℝ I i)

theorem direction : ∃ f : Dual ℝ V, ∀ p i, f (s.axis p i) ≠ 0 := by
  let H (t : P × I) := (Dual.eval ℝ V (s.axis t.1 t.2)).ker
  have h (t : P × I) : H t ≠ ⊤ := by
    have he : s.axis t.1 t.2 ≠ 0 := (map_ne_zero_iff _ (s.frame t.1).symm.injective).mpr
      ((Pi.basisFun ℝ I).ne_zero _)
    obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℝ he
    intro hh
    have hmem : f ∈ H t := by rw [hh]; exact Submodule.mem_top
    exact hf (LinearMap.mem_ker.mp hmem)
  obtain ⟨f,hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top H h
  exact ⟨f,fun p i e ↦ hf (p,i) (LinearMap.mem_ker.mpr e)⟩

def corner (f : Dual ℝ V) (p : P) (i : I) :=
  if 0 < f (s.axis p i) then s.left p i else s.right p i

omit [Fintype P] in
theorem min_corner (f : Dual ℝ V) (p : P) (i : I) : s.gap p i (s.corner f p i) = 0 := by
  rw [s.gap_zero,corner]
  split <;> simp

omit [Fintype P] in
theorem decompose (f : Dual ℝ V) (p : P) (v : V) :
    f v = ∑ i, s.frame p v i * f (s.axis p i) := by
  have e := congrArg (fun z ↦ f ((s.frame p).symm z))
    ((Pi.basisFun ℝ I).sum_repr (s.frame p v))
  simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,axis,
    LinearEquiv.symm_apply_apply] using e.symm

omit [Fintype P] in
theorem later (f : Dual ℝ V) (hf : ∀ p i, f (s.axis p i) ≠ 0) (p q : P)
    (hne : p ≠ q) (he : ∀ i, s.gap q i (s.corner f p i) = 0) :
    f (s.root p) < f (s.root q) := by
  let u := s.root q - s.root p
  have hn : ∀ i, 0 ≤ s.frame p u i * f (s.axis p i) := by
    intro i
    have ha := he i
    unfold corner at ha
    rw [show u = s.root q - s.root p from rfl,s.diff]
    split at ha
    · rw [ha,sub_zero]
      exact mul_nonneg (s.gap_nonneg _ _ _) (by positivity)
    · rw [ha]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (s.gap_nonneg _ _ _))
        (le_of_not_gt (by assumption))
  have hu : u ≠ 0 := sub_ne_zero.mpr (s.distinct.ne hne.symm)
  have hdiff : ∃ i, s.frame p u i ≠ 0 := by
    by_contra! h
    exact hu ((map_eq_zero_iff _ (s.frame p).injective).mp (funext h))
  obtain ⟨i,hi⟩ := hdiff
  have hp : 0 < f u := by
    rw [s.decompose f p u]
    exact sum_pos' (fun j _ ↦ hn j)
      ⟨i,mem_univ _,(hn i).lt_of_ne (mul_ne_zero hi (hf p i)).symm⟩
  rwa [show u = s.root q - s.root p from rfl,map_sub,sub_pos] at hp

end Cells
end DegreeInvariants.Tropical
