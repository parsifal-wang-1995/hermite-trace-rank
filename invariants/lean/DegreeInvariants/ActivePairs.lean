module

public import DegreeInvariants.ContinuousKernel

/-!
# Kernel vectors for the two-term initial systems

A solution of all the difference equations with right-hand sides 1
gives opposite signs at the two endpoints of every edge. Taking
integer parts constructs these signs without any graph library.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Tropical.Cells
open Matrix Module Finset Filter Topology

variable {I J P V : Type} [Fintype I] [Fintype J] [AddCommGroup V] [Module ℝ V]

def initial (s : Cells I J P V) (p : P) (t : ℝ) : Matrix I J ℝ :=
  of fun i j ↦ t ^ s.gap p i j

variable (s : Cells I J P V)

omit [Fintype I] [Fintype J] in
theorem initial_continuous (p : P) : Continuous (s.initial p) :=
  continuous_matrix fun i j ↦ Real.continuous_rpow_const (s.gap_nonneg p i j)

omit [Fintype I] [Fintype J] in
theorem initial_active (p : P) (i : I) (j : J) :
    s.initial p 0 i j ≠ 0 ↔ s.gap p i j = 0 := by
  change (0:ℝ) ^ s.gap p i j ≠ 0 ↔ _
  by_cases h : s.gap p i j = 0
  · simp [h]
  simp [Real.zero_rpow h,h]

omit [Fintype I] in
theorem initial_apply (p : P) (x : J → ℝ) (i : I) :
    (s.initial p 0 *ᵥ x) i = x (s.left p i) + x (s.right p i) := by
  classical
  have he (j : J) : s.initial p 0 i j * x j =
      (if j = s.left p i then x j else 0) + (if j = s.right p i then x j else 0) := by
    have h := s.gap_zero p i j
    change (0:ℝ)^s.gap p i j * _ = _
    by_cases a : j = s.left p i
    · subst j
      simp [h.mpr (.inl rfl),s.separate]
    by_cases b : j = s.right p i
    · rw [ite_eq_right a,ite_eq_left b,h.mpr (.inr b)]
      simp
    have hg := mt h.mp (not_or.mpr ⟨a,b⟩)
    simp [Real.zero_rpow hg,a,b]
  change ∑ j, s.initial p 0 i j * x j = _
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

omit [Fintype I] [Fintype J] in
theorem color (p : P) :
    ∃ r : J → ℝ, (∀ j, r j ≠ 0) ∧ ∀ i, r (s.right p i) = -r (s.left p i) := by
  let v := (s.frame p).symm (fun _ ↦ 1)
  refine ⟨fun j ↦ (-1:ℝ) ^ ⌊s.A j v⌋,fun j ↦ zpow_ne_zero _ (by norm_num),?_⟩
  intro i
  have h : s.frame p v i = 1 :=
    congrFun ((s.frame p).apply_symm_apply (fun _ ↦ 1)) i
  rw [s.edge] at h
  dsimp only
  rw [sub_eq_iff_eq_add.mp h,add_comm,Int.floor_add_one,zpow_add₀ (by norm_num : (-1:ℝ) ≠ 0)]
  simp

omit [Fintype I] in
theorem initial_onto (p : P) : Function.Surjective (s.initial p 0).mulVec := by
  obtain ⟨r,hn,he⟩ := s.color p
  intro u
  let a (i : I) := u i / r (s.right p i)
  let v := (s.frame p).symm a
  refine ⟨fun j ↦ r j * s.A j v,?_⟩
  funext i
  have hh : s.A (s.right p i) v - s.A (s.left p i) v = u i / r (s.right p i) :=
    (s.edge p v i).symm.trans (congrFun ((s.frame p).apply_symm_apply a) i)
  have ha : r (s.left p i) = -r (s.right p i) := by rw [he,neg_neg]
  rw [s.initial_apply,ha,neg_mul,add_comm,← sub_eq_add_neg,← mul_sub,hh,
    mul_div_cancel₀ _ (hn _)]

theorem family (p : P) :
    ∃ y : ℝ → J → ℝ, Continuous y ∧ (∀ j, y 0 j ≠ 0) ∧ (∀ t, s.initial p t *ᵥ y t = 0) ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Function.Surjective (s.initial p t).mulVec := by
  obtain ⟨r,hn,he⟩ := s.color p
  have h : s.initial p 0 *ᵥ r = 0 := by
    funext i
    rw [s.initial_apply,he,add_neg_cancel]
    rfl
  obtain ⟨y,hc,hz,ha,hf⟩ :=
    continuous_kernel (s.initial_continuous p) (s.initial_onto p) h
  exact ⟨y,hc,by rwa [hz],ha,hf⟩

end DegreeInvariants.Tropical.Cells
