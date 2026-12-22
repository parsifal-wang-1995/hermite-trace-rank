module

public import ATG.TensorHall
public import ATG.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrated flag dimensions and the interval inequality

The lattice input is stated explicitly. Its graded subspaces are
monotone and the integral of a nested dimension difference is bounded
by the corresponding difference of sizes. For lattices over a
valuation ring this follows from Smith reduction.
-/

@[expose] public section
noncomputable section
namespace ATG
open Finset MeasureTheory
open scoped Classical

structure Profile (K : Type*) [Field K] (I : Type*) [Fintype I]
    (X : Type*) [Lattice X] where
  size : Size X
  subspace : X → ℝ → Space K I
  level : ∀ x, Monotone (subspace x)
  mono : ∀ {x y}, x ≤ y → ∀ t, subspace x t ≤ subspace y t
  length : ∀ {x y}, x ≤ y → ∀ b : ℝ, 0 ≤ b →
    (∫ t in (0 : ℝ)..b, dim (subspace y t) - dim (subspace x t)) ≤
      size.val y - size.val x

namespace Profile

variable {K : Type*} [Field K] {I J : Type*} [Fintype I] [Fintype J]
    {X Y : Type*} [Lattice X] [Lattice Y]

omit [Fintype I] in
theorem keep_mono {S T : Space K I} (P : I → Prop) (h : S ≤ T) : keep S P ≤ keep T P := by
  rintro x ⟨hx,hp⟩
  exact ⟨h hx,hp⟩

theorem sub_keep {S T : Space K I} (P : I → Prop) (h : S ≤ T) :
    dim (keep T P) - dim (keep S P) ≤ dim T - dim S := by
  have hp := dim_mono (Submodule.map_mono (f := mask K (fun i ↦ ¬P i)) h)
  change dim (proj S _) ≤ dim (proj T _) at hp
  have ht := proj_complement T (fun i ↦ ¬P i)
  have hs := proj_complement S (fun i ↦ ¬P i)
  simp only [not_not] at ht hs
  linarith only [ht,hs,hp]

def lower (a : Profile K I X) (p : I → ℝ) (b : ℝ) (x : X) :=
  ∫ t in (0:ℝ)..b, low p (a.subspace x t)

def upper (a : Profile K I X) (p : I → ℝ) (b : ℝ) (x : X) :=
  ∫ t in (0:ℝ)..b, high p (a.subspace x t)

def onLevel (a : Profile K I X) (p : I → ℝ) (b c : ℝ) (x : X) :=
  ∫ t in (0:ℝ)..b, dim (keep (a.subspace x t) (fun i ↦ c ≤ p i))

def projected (a : Profile K I X) (p : I → ℝ) (b c : ℝ) (x : X) :=
  ∫ t in (0:ℝ)..b, dim (proj (a.subspace x t) (fun i ↦ c ≤ p i))

variable (a : Profile K I X) (p : I → ℝ) {b : ℝ}

theorem low_level (x : X) : Monotone (fun t ↦ low p (a.subspace x t)) :=
  fun _ _ h ↦ low_mono p (a.level x h)

theorem high_level (x : X) : Monotone (fun t ↦ high p (a.subspace x t)) :=
  fun _ _ h ↦ high_mono p (a.level x h)

theorem lower_mono (hb : 0 ≤ b) : Monotone (a.lower p b) :=
  fun _ _ h ↦ intervalIntegral.integral_mono_on hb
    ((a.low_level p _).intervalIntegrable) ((a.low_level p _).intervalIntegrable)
    (fun t _ ↦ low_mono p (a.mono h t))

theorem upper_mono (hb : 0 ≤ b) : Monotone (a.upper p b) :=
  fun _ _ h ↦ intervalIntegral.integral_mono_on hb
    ((a.high_level p _).intervalIntegrable) ((a.high_level p _).intervalIntegrable)
    (fun t _ ↦ high_mono p (a.mono h t))

theorem onLevel_mono (c : ℝ) (x : X) :
    Monotone (fun t ↦ dim (keep (a.subspace x t) (fun i ↦ c ≤ p i))) :=
  fun _ _ h ↦ dim_mono (keep_mono _ (a.level x h))

theorem projected_mono (c : ℝ) (x : X) :
    Monotone (fun t ↦ dim (proj (a.subspace x t) (fun i ↦ c ≤ p i))) :=
  fun _ _ h ↦ dim_mono (Submodule.map_mono (a.level x h))

theorem sum_lower (b : ℝ) (x : X) :
    a.lower p b x = ∑ c : levels p, gap p c * a.onLevel p b c x := by
  have h (c : ℝ) (_ : c ∈ levels p) :
      IntervalIntegrable
        (fun t ↦ gap p c * dim (keep (a.subspace x t) (fun i ↦ c ≤ p i))) volume 0 b :=
    (a.onLevel_mono p c x).intervalIntegrable.const_mul _
  unfold lower low
  rw [intervalIntegral.integral_finsetSum h]
  simp only [intervalIntegral.integral_const_mul, onLevel]
  exact (sum_coe_sort _ _).symm

theorem sum_upper (b : ℝ) (x : X) :
    a.upper p b x = ∑ c : levels p, gap p c * a.projected p b c x := by
  have h (c : ℝ) (_ : c ∈ levels p) :
      IntervalIntegrable
        (fun t ↦ gap p c * dim (proj (a.subspace x t) (fun i ↦ c ≤ p i))) volume 0 b :=
    (a.projected_mono p c x).intervalIntegrable.const_mul _
  unfold upper high
  rw [intervalIntegral.integral_finsetSum h]
  simp only [intervalIntegral.integral_const_mul, projected]
  exact (sum_coe_sort _ _).symm

theorem onLevel_loss (hb : 0 ≤ b) (c : ℝ) (x y : X) :
    a.onLevel p b c x ≤ a.onLevel p b c y + a.size.loss x y := by
  have hdim (z : X) : Monotone (fun t ↦ dim (a.subspace z t)) :=
    fun _ _ h ↦ dim_mono (a.level z h)
  have h₁ (z z' : X) (hh : z ≤ z') :
      a.onLevel p b c z' - a.onLevel p b c z ≤ a.size.val z' - a.size.val z := by
    unfold onLevel
    have hj (u : X) : IntervalIntegrable
        (fun t ↦ dim (keep (a.subspace u t) (fun i ↦ c ≤ p i))) volume 0 b :=
      (a.onLevel_mono p c u).intervalIntegrable
    rw [← intervalIntegral.integral_sub (hj z') (hj z)]
    apply le_trans _ (a.length hh b hb)
    exact intervalIntegral.integral_mono_on hb ((hj z').sub (hj z))
      ((hdim z').intervalIntegrable.sub (hdim z).intervalIntegrable)
      (fun t _ ↦ sub_keep _ (a.mono hh t))
  have h₂ : a.onLevel p b c x ≤ a.onLevel p b c (x ⊔ y) :=
    intervalIntegral.integral_mono_on hb
      (a.onLevel_mono p c x).intervalIntegrable (a.onLevel_mono p c _).intervalIntegrable
      (fun t _ ↦ dim_mono (keep_mono _ (a.mono le_sup_left t)))
  unfold Size.loss
  linarith only [h₁ y (x ⊔ y) le_sup_right,h₂]

theorem diagonal_bound [Nonempty I] (hp : ∀ i, 0 ≤ p i) (hb : 0 ≤ b)
    (D : levels p → X → X)
    (hm : ∀ c, Monotone (D c)) (hj : ∀ c x y, D c (x ⊔ y) = D c x ⊔ D c y)
    (hd : ∀ (c : levels p) x t, dim (proj (a.subspace x t) (fun i ↦ c.val ≤ p i)) ≤
      dim (keep (a.subspace (D c x) t) (fun i ↦ c.val ≤ p i))) :
    Bound (a.upper p b) (a.lower p b) (interval a.size D (fun c ↦ c.val)) := by
  let : Nonempty (levels p) := (levels_nonempty p).to_subtype
  refine interval_bound a.size D (fun c ↦ c.val) (fun c ↦ gap p c)
    (fun c ↦ a.projected p b c) (fun c ↦ a.onLevel p b c) _ _
    (fun c ↦ gap_nonneg p c c.property) (fun c ↦ gap_le p hp c.property)
    (fun x ↦ (a.sum_upper p b x).le) (fun x ↦ (a.sum_lower p b x).ge)
    (a.lower_mono p hb) hm hj ?_ (fun c ↦ a.onLevel_loss p hb c)
  intro c x
  exact intervalIntegral.integral_mono_on hb (a.projected_mono p c x).intervalIntegrable
    (a.onLevel_mono p c _).intervalIntegrable (fun t _ ↦ hd c x t)

theorem middle_bound {A : Type*} (a' : Profile K J Y) (q : J → ℝ) (hb : 0 ≤ b)
    (M : X → Y) (hm : Monotone M) (hj : ∀ x y, M (x ⊔ y) = M x ⊔ M y)
    (f : A → Arrow K I J) (hf : Hall p q f)
    (h : ∀ x t j, (a.subspace x t).map (f j) ≤ a'.subspace (M x) t) :
    Bound (a.lower p b) (a'.upper q b) (transport M) := by
  refine transport_bound _ _ _ (a'.upper_mono q hb) hm hj ?_
  intro x
  exact intervalIntegral.integral_mono_on hb (a.low_level p x).intervalIntegrable
    (a'.high_level q _).intervalIntegrable (fun t _ ↦ hf _ _ (h x t))

end Profile
end ATG
