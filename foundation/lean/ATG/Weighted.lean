module

public import ATG.Flags

/-!
# The two weighted sizes of a subspace

Use the dimensions of intersection with, and projection onto, each
heavy coordinate prefix. Under a rectangular identification, taking
successive row spaces can only increase the minimum and decrease
the maximum. This holds even if the row order does not sort the
product weights.
-/

@[expose] public section
noncomputable section

namespace ATG

open Finset
open scoped Classical
variable {K : Type*} [Field K] {I J D : Type*} [Fintype I] [Fintype J] [Fintype D]

def low (p : I → ℝ) (S : Space K I) : ℝ :=
  ∑ t ∈ levels p, gap p t * dim (keep S (fun i ↦ t ≤ p i))

def high (p : I → ℝ) (S : Space K I) : ℝ :=
  ∑ t ∈ levels p, gap p t * dim (proj S (fun i ↦ t ≤ p i))

theorem low_mono (p : I → ℝ) {S T : Space K I} (h : S ≤ T) : low p S ≤ low p T := by
  apply sum_le_sum
  intro t ht
  refine mul_le_mul_of_nonneg_left (dim_mono ?_) (gap_nonneg _ _ ht)
  rintro x ⟨hx,hx'⟩
  exact ⟨h hx,hx'⟩

theorem high_mono (p : I → ℝ) {S T : Space K I} (h : S ≤ T) : high p S ≤ high p T := by
  apply sum_le_sum
  intro t ht
  exact mul_le_mul_of_nonneg_left (dim_mono (Submodule.map_mono h)) (gap_nonneg _ _ ht)

theorem threshold_sum (p : D → ℝ) (hp : ∀ d, 0 ≤ p d)
    (w : J → ℝ) (h : ∀ j, ∃ d, p d = w j) (f : J → ℝ) :
    (∑ t ∈ levels p, gap p t * ∑ j, if t ≤ w j then f j else 0) = ∑ j, w j * f j := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  obtain ⟨d,hd⟩ := h j
  rw [← hd]
  calc
    _ = (∑ t ∈ levels p, if t ≤ p d then gap p t else 0) * f j := by
      rw [sum_mul]
      apply sum_congr rfl
      intro t _
      by_cases ht : t ≤ p d <;> simp [ht]
    _ = _ := by rw [sum_gap p hp]

private theorem scalar_low_aux [LinearOrder J] (p : D → ℝ) (hp : ∀ d, 0 ≤ p d)
    (w : J → ℝ) (hw : Monotone w) (h : ∀ j, ∃ d, p d = w j) (S : Space K J) :
    (∑ t ∈ levels p, gap p t * dim (keep S (fun j ↦ t ≤ w j))) =
      ∑ j, w j * dim (layer S (Equiv.prodPUnit.{0,_} J) j) := by
  refine Eq.trans ?_ (threshold_sum p hp w h
    (fun j ↦ dim (layer S (Equiv.prodPUnit.{0,_} J) j)))
  apply sum_congr rfl
  intro t _
  exact congrArg (gap p t * ·) (keep_suffix S (Equiv.prodPUnit.{0,_} J)
    (fun j ↦ t ≤ w j) (fun j hj k hjk ↦ hj.trans (hw hjk)))

private theorem scalar_high_aux [LinearOrder J] (p : D → ℝ) (hp : ∀ d, 0 ≤ p d)
    (w : J → ℝ) (hw : Antitone w) (h : ∀ j, ∃ d, p d = w j) (S : Space K J) :
    (∑ t ∈ levels p, gap p t * dim (proj S (fun j ↦ t ≤ w j))) =
      ∑ j, w j * dim (layer S (Equiv.prodPUnit.{0,_} J) j) := by
  refine Eq.trans ?_ (threshold_sum p hp w h
    (fun j ↦ dim (layer S (Equiv.prodPUnit.{0,_} J) j)))
  apply sum_congr rfl
  intro t _
  exact congrArg (gap p t * ·) (proj_prefix S (Equiv.prodPUnit.{0,_} J)
    (fun j ↦ t ≤ w j) (fun j hj k hkj ↦ hj.trans (hw hkj)))

theorem scalar_low (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ j, ∃ d, p d = a * w j) (S : Space K J) :
    (∑ t ∈ levels p, gap p t * dim (keep S (fun j ↦ t ≤ a * w j))) = a * low w S := by
  let := increasing w
  have hh : Monotone w := increasing_mono w
  rw [scalar_low_aux p hp (fun j ↦ a * w j)
    (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hh hij) ha) h S,
    low, scalar_low_aux w hw w hh (fun j ↦ ⟨j,rfl⟩), mul_sum]
  simp only [mul_assoc]

theorem scalar_high (p : D → ℝ) (hp : ∀ d, 0 ≤ p d) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ j, ∃ d, p d = a * w j) (S : Space K J) :
    (∑ t ∈ levels p, gap p t * dim (proj S (fun j ↦ t ≤ a * w j))) = a * high w S := by
  let := increasing (fun j ↦ -w j)
  have hh : Antitone w := fun _ _ h' ↦ neg_le_neg_iff.mp (increasing_mono (fun j ↦ -w j) h')
  rw [scalar_high_aux p hp (fun j ↦ a * w j)
    (fun _ _ hij ↦ mul_le_mul_of_nonneg_left (hh hij) ha) h S,
    high, scalar_high_aux w hw w hh (fun j ↦ ⟨j,rfl⟩), mul_sum]
  simp only [mul_assoc]

variable [LinearOrder I]

omit [Fintype I] [Fintype J] [Fintype D] in
theorem layer_keep (S : Space K D) (g : I × J ≃ D) (i : I) (P : D → Prop) :
    layer (keep S P) g i ≤ keep (layer S g i) (fun j ↦ P (g (i,j))) := by
  intro y hy
  obtain ⟨x,hx,hz,hxy⟩ := (mem_layer _ _ _ _).mp hy
  obtain ⟨hx,hx'⟩ := (mem_keep _ _ _).mp hx
  subst y
  exact ⟨(mem_layer _ _ _ _).mpr ⟨x,hx,hz,rfl⟩, fun j hj ↦ hx' (g (i,j)) hj⟩

omit [Fintype I] [Fintype J] [Fintype D] in
theorem layer_proj (S : Space K D) (g : I × J ≃ D) (i : I) (P : D → Prop) :
    proj (layer S g i) (fun j ↦ P (g (i,j))) ≤ layer (proj S P) g i := by
  intro y hy
  obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hy
  obtain ⟨x,hx,hz,rfl⟩ := (mem_layer _ _ _ _).mp hu
  apply (mem_layer _ _ _ _).mpr
  refine ⟨mask K P x, Submodule.mem_map.mpr ⟨x,hx,rfl⟩, ?_, rfl⟩
  intro k hk
  ext j
  have h : x (g (k,j)) = 0 := congrFun (hz k hk) j
  simp [row_apply, mask_apply, h]

theorem product_low_le (S : Space K D) (g : I × J ≃ D)
    (p : I → ℝ) (w : J → ℝ) (r : D → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ j, 0 ≤ w j) (hr : ∀ i j, r (g (i,j)) = p i * w j) :
    low r S ≤ ∑ i, p i * low w (layer S g i) := by
  have h : ∀ d, 0 ≤ r d := by
    intro d
    obtain ⟨⟨i,j⟩,rfl⟩ := g.surjective d
    rw [hr]
    exact mul_nonneg (hp i) (hw j)
  unfold low
  conv_lhs =>
    arg 2; ext t
    rw [total_layers _ g, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  change _ ≤ p i * low w (layer S g i)
  rw [← scalar_low r h w hw _ (hp i) (fun j ↦ ⟨g (i,j),hr i j⟩)]
  apply sum_le_sum
  intro t ht
  refine mul_le_mul_of_nonneg_left (dim_mono ?_) (gap_nonneg _ _ ht)
  simpa only [hr] using layer_keep S g i (fun d ↦ t ≤ r d)

theorem le_product_high (S : Space K D) (g : I × J ≃ D)
    (p : I → ℝ) (w : J → ℝ) (r : D → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ j, 0 ≤ w j) (hr : ∀ i j, r (g (i,j)) = p i * w j) :
    (∑ i, p i * high w (layer S g i)) ≤ high r S := by
  have h : ∀ d, 0 ≤ r d := by
    intro d
    obtain ⟨⟨i,j⟩,rfl⟩ := g.surjective d
    rw [hr]
    exact mul_nonneg (hp i) (hw j)
  unfold high
  conv_rhs =>
    arg 2; ext t
    rw [total_layers _ g, mul_sum]
  rw [sum_comm (s := levels r)]
  apply sum_le_sum
  intro i _
  change p i * high w (layer S g i) ≤ _
  rw [← scalar_high r h w hw _ (hp i) (fun j ↦ ⟨g (i,j),hr i j⟩)]
  apply sum_le_sum
  intro t ht
  refine mul_le_mul_of_nonneg_left (dim_mono ?_) (gap_nonneg _ _ ht)
  simpa only [hr] using layer_proj S g i (fun d ↦ t ≤ r d)

end ATG
