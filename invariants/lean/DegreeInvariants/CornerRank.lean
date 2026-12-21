module

public import DegreeInvariants.TropicalCells

/-!
# Independent tensors of the edges of the mixed cells

Each local factor can have arbitrary nonzero coefficients on the
two active terms. The same family of pivots works over any field.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Tropical
open Module Finset

variable {K I J P V : Type} [Field K] [Fintype I] [Fintype P] [AddCommGroup V] [Module ℝ V]

theorem triangular (score : P → ℝ) (x : P → J → K) (key : P → J)
    (hd : ∀ p, x p (key p) ≠ 0)
    (ht : ∀ p q, p ≠ q → x q (key p) ≠ 0 → score p < score q) :
    LinearIndependent K x := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c he i
  by_contra hn
  let R := univ.filter fun p ↦ c p ≠ 0
  have hr : R.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩
  obtain ⟨p,hp,hmax⟩ := R.exists_max_image score hr
  have h := congrFun he (key p)
  rw [Finset.sum_apply] at h
  simp only [Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at h
  rw [sum_eq_single_of_mem p (mem_univ p)] at h
  · exact mul_ne_zero (mem_filter.mp hp).2 (hd p) h
  intro q hq hne
  by_cases hh : c q = 0
  · rw [hh,zero_mul]
  have hle := hmax _ (mem_filter.mpr ⟨hq,hh⟩)
  have hz : x q (key p) = 0 :=
    Classical.byContradiction fun h' ↦ hle.not_gt (ht p q hne.symm h')
  rw [hz,mul_zero]

namespace Cells

variable (s : Cells I J P V)

def product (W : P → I → J → K) (p : P) (w : I → J) : K := ∏ i, W p i (w i)

def Supported (W : P → I → J → K) : Prop :=
  ∀ p i j, W p i j ≠ 0 ↔ s.gap p i j = 0

theorem corner_matrix {W : P → I → J → K} (h : s.Supported W)
    (f : Dual ℝ V) (hf : ∀ p i, f (s.axis p i) ≠ 0) :
    LinearIndependent K (fun p : P ↦ fun q : P ↦ product W p (s.corner f q)) := by
  apply triangular (fun p ↦ f (s.root p)) _ id
  · intro p
    exact prod_ne_zero_iff.mpr fun i _ ↦ (h _ _ _).mpr (s.min_corner f p i)
  intro p q hn ha
  exact s.later f hf p q hn fun i ↦ (h _ _ _).mp ((prod_ne_zero_iff.mp ha) i (mem_univ i))

theorem product_independent {W : P → I → J → K} (h : s.Supported W) :
    LinearIndependent K (product W) := by
  obtain ⟨f,hf⟩ := s.direction
  apply triangular (fun p ↦ f (s.root p)) _ (s.corner f)
  · intro p
    exact prod_ne_zero_iff.mpr fun i _ ↦ (h _ _ _).mpr (s.min_corner f p i)
  intro p q hn ha
  exact s.later f hf p q hn fun i ↦ (h _ _ _).mp ((prod_ne_zero_iff.mp ha) i (mem_univ i))

variable [DecidableEq J]

def edges (K : Type) [Field K] (p : P) (i : I) (j : J) : K :=
  (if j = s.left p i then 1 else 0) - (if j = s.right p i then 1 else 0)

theorem edge_independence (K : Type) [Field K] :
    LinearIndependent K (product (s.edges K)) := by
  apply s.product_independent
  intro p i j
  by_cases a : j = s.left p i
  · subst j
    simp [edges,s.gap_zero,s.separate]
  by_cases b : j = s.right p i
  · simp [edges,s.gap_zero,b,(s.separate p i).symm]
  simp [edges,s.gap_zero,a,b]

end Cells
end DegreeInvariants.Tropical
