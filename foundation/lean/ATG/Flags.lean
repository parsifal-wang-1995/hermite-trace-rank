module

public import ATG.Levels
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Coordinate subspaces, projections and successive row spaces
-/

@[expose] public section
noncomputable section

namespace ATG

open Finset
open scoped Classical

abbrev Space (K : Type*) [Field K] (I : Type*) := Submodule K (I → K)

variable {K : Type*} [Field K] {I J D : Type*}

def keep (S : Space K D) (P : D → Prop) : Space K D where
  carrier := {x | x ∈ S ∧ ∀ d, ¬P d → x d = 0}
  add_mem' := by
    rintro x y ⟨hx, hxp⟩ ⟨hy, hyp⟩
    exact ⟨S.add_mem hx hy, fun d hd ↦ by simp [hxp d hd, hyp d hd]⟩
  zero_mem' := ⟨S.zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' := by
    rintro a x ⟨hx, hxp⟩
    exact ⟨S.smul_mem a hx, fun d hd ↦ by simp [hxp d hd]⟩

theorem mem_keep (S : Space K D) (P : D → Prop) (x : D → K) :
    x ∈ keep S P ↔ x ∈ S ∧ ∀ d, ¬P d → x d = 0 := Iff.rfl

def mask (K : Type*) [Field K] (P : D → Prop) : (D → K) →ₗ[K] (D → K) where
  toFun x d := if P d then x d else 0
  map_add' x y := by ext i; by_cases h : P i <;> simp [h]
  map_smul' a x := by ext i; by_cases h : P i <;> simp [h]

theorem mask_apply (P : D → Prop) (x : D → K) (d : D) :
    mask K P x d = if P d then x d else 0 := rfl

def proj (S : Space K D) (P : D → Prop) := S.map (mask K P)

def dim (S : Space K D) := (Module.finrank K S : ℝ)

theorem dim_mono [Fintype D] {S T : Space K D} (h : S ≤ T) :
    dim S ≤ dim T := by
  unfold dim
  exact_mod_cast Submodule.finrank_mono h

theorem dim_nonneg (S : Space K D) : 0 ≤ dim S := Nat.cast_nonneg _

@[simp] theorem dim_bot : dim (⊥ : Space K D) = 0 := by simp [dim]

theorem rank_split [Fintype D] (S : Space K D) (f : (D → K) →ₗ[K] (J → K)) :
    dim (S.map f) + dim (S ⊓ LinearMap.ker f) = dim S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq S, Submodule.map_comap_subtype] at h
  unfold dim
  exact_mod_cast h

theorem proj_complement [Fintype D] (S : Space K D) (P : D → Prop) :
    dim (proj S P) + dim (keep S (fun x ↦ ¬P x)) = dim S := by
  have eq : S ⊓ LinearMap.ker (mask K P) = keep S (fun x ↦ ¬P x) := by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, mem_keep, not_not]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun d hd ↦ by simpa [mask_apply, hd] using congrFun h d⟩
    · rintro ⟨hx, h⟩
      refine ⟨hx, funext fun d ↦ ?_⟩
      by_cases hd : P d
      · simp [mask_apply, hd, h d hd]
      · simp [mask_apply, hd]
  rw [← eq]
  exact rank_split _ _

/-- The row indexed by i in the rectangular coordinate system g. -/
def row (K : Type*) [Field K] (g : I × J ≃ D) (i : I) :
    (D → K) →ₗ[K] (J → K) where
  toFun x j := x (g (i,j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def flip (g : I × J ≃ D) := (Equiv.prodComm J I).trans g

theorem row_apply (g : I × J ≃ D) (x : D → K) (i : I) (j : J) :
    row K g i x j = x (g (i,j)) := rfl

def rows (S : Space K D) (g : I × J ≃ D) (P : I → Prop) :=
  keep S (fun d ↦ P (g.symm d).1)

theorem mem_rows (S : Space K D) (g : I × J ≃ D) (P : I → Prop) (x : D → K) :
    x ∈ rows S g P ↔ x ∈ S ∧ ∀ i, ¬P i → row K g i x = 0 := by
  rw [rows, mem_keep]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun i hi ↦ funext fun j ↦ ?_⟩
    exact h (g (i,j)) (by simpa using hi)
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun d hd ↦ ?_⟩
    simpa [row_apply] using congrFun (h (g.symm d).1 hd) (g.symm d).2

variable [LinearOrder I]

/-- Set earlier rows to zero and take the image in row i. -/
def layer (S : Space K D) (g : I × J ≃ D) (i : I) :=
  (rows S g (fun k ↦ i ≤ k)).map (row K g i)

theorem mem_layer (S : Space K D) (g : I × J ≃ D) (i : I) (y : J → K) :
    y ∈ layer S g i ↔ ∃ x ∈ S, (∀ k, k < i → row K g k x = 0) ∧ row K g i x = y := by
  simp only [layer, Submodule.mem_map, mem_rows, not_le, and_assoc]

theorem split_rows [Fintype D] (S : Space K D) (g : I × J ≃ D) (i : I) :
    dim (layer S g i) + dim (rows S g (i < ·)) = dim (rows S g (i ≤ ·)) := by
  have eq : rows S g (i ≤ ·) ⊓ LinearMap.ker (row K g i) = rows S g (i < ·) := by
    ext x
    simp only [Submodule.mem_inf, mem_rows, LinearMap.mem_ker, not_le, not_lt]
    constructor
    · rintro ⟨⟨hx, h⟩, hi⟩
      refine ⟨hx, fun k hk ↦ ?_⟩
      rcases hk.eq_or_lt with rfl|hk
      · exact hi
      · exact h k hk
    · rintro ⟨hx,h⟩
      exact ⟨⟨hx, fun k hk ↦ h k hk.le⟩, h i le_rfl⟩
  rw [← eq]
  exact rank_split _ _

theorem dim_rows_suffix [Fintype D] (S : Space K D) (g : I × J ≃ D) (s : Finset I)
    (upper : ∀ i ∈ s, ∀ k, i ≤ k → k ∈ s) :
    dim (rows S g (· ∈ s)) = ∑ i ∈ s, dim (layer S g i) := by
  induction s using Finset.induction_on_min with
  | empty =>
    have h : rows S g (· ∈ (∅ : Finset I)) = ⊥ := by
      ext x
      simp only [rows, mem_keep, notMem_empty, not_false_eq_true, true_implies,
        Submodule.mem_bot]
      exact ⟨fun h ↦ funext h.2, by rintro rfl; exact ⟨S.zero_mem, fun _ ↦ rfl⟩⟩
    rw [h, dim_bot, sum_empty]
  | @insert a s ha ih =>
    have hac : a ∉ s := fun h ↦ (ha a h).false
    have eq : (· ∈ insert a s) = (a ≤ ·) := by
      funext k
      apply propext
      constructor
      · intro hk
        rcases mem_insert.mp hk with rfl|hk
        · exact le_rfl
        · exact (ha k hk).le
      · exact upper _ (mem_insert_self a s) k
    have eq' : (· ∈ s) = (a < ·) := by
      funext k
      apply propext
      refine ⟨ha k, fun hk ↦ ?_⟩
      exact (mem_insert.mp (upper a (mem_insert_self _ _) k hk.le)).resolve_left hk.ne'
    have hh : ∀ i ∈ s, ∀ k, i ≤ k → k ∈ s := by
      intro i hi k hik
      rw [show k ∈ s ↔ a < k from Iff.of_eq (congrFun eq' k)]
      exact (ha i hi).trans_le hik
    rw [sum_insert hac, ← ih hh, eq, eq', split_rows]

variable [Fintype I] [Fintype D]

theorem total_layers (S : Space K D) (g : I × J ≃ D) :
    dim S = ∑ i, dim (layer S g i) := by
  have h := dim_rows_suffix S g univ fun _ _ k _ ↦ mem_univ k
  have eq : rows S g (· ∈ (univ : Finset I)) = S := by
    ext
    simp [rows, mem_keep]
  rwa [eq] at h

theorem keep_suffix (S : Space K D) (g : I × J ≃ D) (P : I → Prop)
    (upper : ∀ i, P i → ∀ k, i ≤ k → P k) :
    dim (rows S g P) = ∑ i, if P i then dim (layer S g i) else 0 := by
  have h := dim_rows_suffix S g (univ.filter P) (by
    simp only [mem_filter, mem_univ, true_and]
    exact upper)
  rw [sum_filter] at h
  simpa only [mem_filter, mem_univ, true_and] using h

theorem proj_prefix (S : Space K D) (g : I × J ≃ D) (P : I → Prop)
    (lower : ∀ i, P i → ∀ k, k ≤ i → P k) :
    dim (proj S (fun d ↦ P (g.symm d).1)) =
      ∑ i, if P i then dim (layer S g i) else 0 := by
  have hh := keep_suffix S g (fun i ↦ ¬P i) (fun i hi k hik hp ↦ hi (lower k hp i hik))
  have h := proj_complement S (fun d ↦ P (g.symm d).1)
  change _ + dim (rows S g (fun i ↦ ¬P i)) = _ at h
  rw [hh, total_layers S g] at h
  refine add_right_cancel (h.trans ?_)
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hP : P i <;> simp [hP]

end ATG
