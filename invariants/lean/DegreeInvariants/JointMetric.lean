module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# The joint comparison of rows and prices

At a finite threshold, the length of the image is computed by joining
with a moving kernel. We prove the resulting inequality for every
modular length and specialize to dimensions. We then give the lattice
and optimization arguments for the two-sided comparison of distances.
The analytic identification of the price function is a separate input.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.JointMetric

variable {X P : Type*} [Lattice X] [Lattice P]

def Joint (B : X → P → ℝ) : Prop :=
  ∀ x y p q, B (x ⊔ y) (p ⊔ q) + B (x ⊓ y) (p ⊓ q) ≤ B x p + B y q

def Submodular (f : X → ℝ) : Prop :=
  ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y

def gap (f : X → ℝ) (x y : X) := 2 * f (x ⊔ y) - f x - f y

theorem kernel (f : X → ℝ) (mono : Monotone f)
    (modular : ∀ x y, f (x ⊔ y) + f (x ⊓ y) = f x + f y) :
    Joint (fun x p ↦ f (x ⊔ p) - f p) := by
  intro x y p q
  have inc : (x ⊓ y) ⊔ (p ⊓ q) ≤ (x ⊔ p) ⊓ (y ⊔ q) :=
    le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right)
  have top : (x ⊔ p) ⊔ (y ⊔ q) = (x ⊔ y) ⊔ (p ⊔ q) := by
    ac_rfl
  have eq := modular (x ⊔ p) (y ⊔ q)
  rw [top] at eq
  linarith only [eq, mono inc, modular p q]

theorem projected_dimension {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] :
    Joint (fun x p : Submodule K V ↦
      (Module.finrank K ↥(x ⊔ p) : ℝ) - Module.finrank K p) := by
  apply kernel (fun x : Submodule K V ↦ (Module.finrank K x : ℝ))
  · intro x y h
    dsimp only
    exact_mod_cast Submodule.finrank_mono h
  · intro x y
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq x y

theorem Joint.pull {B : X → P → ℝ} (hB : Joint B) {U : Type*} [Lattice U]
    (k : U → P) (joins : ∀ p q, k (p ⊔ q) = k p ⊔ k q)
    (meets : ∀ p q, k (p ⊓ q) = k p ⊓ k q) :
    Joint (fun x u ↦ B x (k u)) := by
  intro x y p q
  dsimp only
  rw [joins, meets]
  apply hB

/-- Includes discrete threshold sums after a common ramified extension. -/
theorem aggregate {I : Type*} (s : Finset I) (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (f : I → X → P → ℝ) (hf : ∀ i ∈ s, Joint (f i)) :
    Joint (fun x p ↦ ∑ i ∈ s, w i * f i x p) := by
  intro x y p q
  dsimp only
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hf i hi x y p q) (hw i hi)

/-- An arbitrary finite family of finite-dimensional threshold quotients. -/
theorem kernel_sum {I K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (s : Finset I) (w : I → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (k : I → P → Submodule K V) (joins : ∀ i p q, k i (p ⊔ q) = k i p ⊔ k i q)
    (meets : ∀ i p q, k i (p ⊓ q) = k i p ⊓ k i q) :
    Joint (fun (x : Submodule K V) p ↦ ∑ i ∈ s, w i *
      ((Module.finrank K ↥(x ⊔ k i p) : ℝ) - Module.finrank K (k i p))) := by
  exact aggregate s w hw (fun i x p ↦
    ((Module.finrank K ↥(x ⊔ k i p) : ℝ) - Module.finrank K (k i p)))
    (fun i _ ↦ projected_dimension.pull (k i) (joins i) (meets i))

theorem Joint.charge {B : X → P → ℝ} (hB : Joint B) (c : P → ℝ)
    (hc : ∀ p q, c (p ⊔ q) + c (p ⊓ q) = c p + c q) :
    Joint (fun x p ↦ B x p + c p) := by
  intro x y p q
  linarith only [hB x y p q, hc p q]

/-- No compactness or uniqueness is needed to pass to the infimum. -/
theorem Joint.infimum {B : X → P → ℝ} (hB : Joint B) (f : X → ℝ)
    (lower : ∀ x p, f x ≤ B x p)
    (approx : ∀ x (ε : ℝ), 0 < ε → ∃ p, B x p < f x + ε) :
    Submodular f := by
  intro x y
  by_contra! h
  let ε := (f (x ⊔ y) + f (x ⊓ y) - (f x + f y)) / 3
  have pos : 0 < ε := by unfold ε; linarith only [h]
  obtain ⟨p, hp⟩ := approx x ε pos
  obtain ⟨q, hq⟩ := approx y ε pos
  unfold ε at hp hq
  linarith only [h, hp, hq, hB x y p q, lower (x ⊔ y) (p ⊔ q), lower (x ⊓ y) (p ⊓ q)]

theorem Joint.prices {B : X → P → ℝ} (hB : Joint B) (p : X → P)
    (best : ∀ x q, B x (p x) ≤ B x q)
    (unique : ∀ x q, B x q ≤ B x (p x) → p x = q) : Monotone p := by
  intro x y h
  have cmp := hB x y (p x) (p y)
  rw [sup_eq_right.mpr h, inf_eq_left.mpr h] at cmp
  have eq : p x = p x ⊓ p y := unique x _ (by linarith only [cmp, best y (p x ⊔ p y)])
  exact eq.le.trans inf_le_right

theorem Joint.increment {B : X → P → ℝ} (hB : Joint B) {x y : X} (h : x ≤ y) :
    Antitone (fun p ↦ B y p - B x p) := by
  intro p q hp
  have cmp := hB y x p q
  rw [sup_eq_left.mpr h, inf_eq_right.mpr h, sup_eq_right.mpr hp, inf_eq_left.mpr hp] at cmp
  linarith only [cmp]

theorem Joint.squeeze {B : X → P → ℝ} (hB : Joint B) (p : X → P)
    (best : ∀ x q, B x (p x) ≤ B x q)
    {x y : X} (h : x ≤ y) {lo hi : P} (hl : lo ≤ p x) (hu : p y ≤ hi) :
    B y hi - B x hi ≤ B y (p y) - B x (p x) ∧
      B y (p y) - B x (p x) ≤ B y lo - B x lo := by
  constructor
  · linarith only [hB.increment h hu, best x (p y)]
  · linarith only [hB.increment h hl, best y (p x)]

theorem joint_bounds {B : X → P → ℝ} (hB : Joint B) (p : X → P)
    (best : ∀ x q, B x (p x) ≤ B x q)
    {lo hi : P} (hl : ∀ x, lo ≤ p x) (hu : ∀ x, p x ≤ hi)
    (x y : X) :
    gap (fun z ↦ B z hi) x y ≤ gap (fun z ↦ B z (p z)) x y ∧
      gap (fun z ↦ B z (p z)) x y ≤ gap (fun z ↦ B z lo) x y := by
  have h₁ := hB.squeeze p best le_sup_left (hl x) (hu (x ⊔ y))
  have h₂ := hB.squeeze p best le_sup_right (hl y) (hu (x ⊔ y))
  unfold gap
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

/-- Comparison constants carried by the two constant-price slices. -/
theorem metric_bounds {B : X → P → ℝ} (hB : Joint B) (p : X → P)
    (best : ∀ x q, B x (p x) ≤ B x q)
    {lo hi : P} (hl : ∀ x, lo ≤ p x) (hu : ∀ x, p x ≤ hi)
    (g : X → ℝ) (a b c d : ℝ) (low : ∀ x, B x hi = a * g x + c)
    (high : ∀ x, B x lo = b * g x + d) (x y : X) :
    a * gap g x y ≤ gap (fun z ↦ B z (p z)) x y ∧
      gap (fun z ↦ B z (p z)) x y ≤ b * gap g x y := by
  obtain ⟨h₁, h₂⟩ := joint_bounds hB p best hl hu x y
  unfold gap at *
  simp only [low] at h₁
  simp only [high] at h₂
  constructor <;> linarith only [h₁, h₂]

theorem gap_nonneg {f : X → ℝ} (h : Monotone f) (x y : X) : 0 ≤ gap f x y := by
  unfold gap
  linarith only [h (show x ≤ x ⊔ y from le_sup_left), h (show y ≤ x ⊔ y from le_sup_right)]

theorem gap_symm (f : X → ℝ) (x y : X) : gap f x y = gap f y x := by
  unfold gap
  rw [sup_comm x y]
  linarith

theorem gap_zero {f : X → ℝ} (h : StrictMono f) (x y : X) : gap f x y = 0 ↔ x = y := by
  unfold gap
  constructor
  · intro e
    have hx := h.monotone (show x ≤ x ⊔ y from le_sup_left)
    have hy := h.monotone (show y ≤ x ⊔ y from le_sup_right)
    have ex : x = x ⊔ y := by
      by_contra he
      have := h (lt_of_le_of_ne le_sup_left he)
      linarith
    have ey : y = x ⊔ y := by
      by_contra he
      have := h (lt_of_le_of_ne le_sup_right he)
      linarith
    exact ex.trans ey.symm
  · rintro rfl
    rw [sup_idem]
    linarith

theorem triangle {f : X → ℝ} (h : Submodular f) (m : Monotone f)
    (x y z : X) : gap f x z ≤ gap f x y + gap f y z := by
  have h₁ : x ⊔ z ≤ (x ⊔ y) ⊔ (y ⊔ z) := sup_le_sup le_sup_left le_sup_right
  have h₂ : y ≤ (x ⊔ y) ⊓ (y ⊔ z) := le_inf le_sup_right le_sup_left
  unfold gap
  linarith only [m h₁, m h₂, h (x ⊔ y) (y ⊔ z)]

theorem contraction {f : X → ℝ} (h : Submodular f) (m : Monotone f)
    (x y z : X) : gap f (x ⊔ z) (y ⊔ z) ≤ gap f x y := by
  have dec (u : X) (hu : u ≤ x ⊔ y) : f (x ⊔ y ⊔ z) - f (u ⊔ z) ≤ f (x ⊔ y) - f u := by
    have cmp := h (x ⊔ y) (u ⊔ z)
    rw [← sup_assoc, sup_eq_left.mpr hu] at cmp
    linarith only [cmp, m (le_inf hu (show u ≤ u ⊔ z from le_sup_left))]
  have eq : (x ⊔ z) ⊔ (y ⊔ z) = x ⊔ y ⊔ z := by
    rw [sup_sup_sup_comm, sup_idem]
  unfold gap
  rw [eq]
  linarith only [dec x le_sup_left, dec y le_sup_right]

end DegreeInvariants.JointMetric
