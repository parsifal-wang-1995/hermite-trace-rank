module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith

/-!
# Submodularity and nested optimal prices

Each label has a chain of submodules. A nondecreasing modular function
on their lattice, such as length at one precision, gives a submodular
cost on prices. Adding separable charges and minimizing on a fixed
support preserves submodularity, even without attainment.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Prices
open Finset

variable {J P L : Type*} [LinearOrder P] [CompleteLattice L]

def space (W : J → P → L) (p : J → P) : L := ⨆ i, W i (p i)

def Diminishing {α : Type*} [Lattice α] (f : α → ℝ) : Prop :=
  ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y

theorem chain_submodular (W : J → P → L) (hW : ∀ i, Monotone (W i))
    (r : L → ℝ) (hr : Monotone r) (hm : Diminishing r) :
    Diminishing (fun p => r (space W p)) := by
  have mo : Monotone (space W) := fun _ _ h => iSup_mono fun i => hW i (h i)
  intro p q
  have eq : space W (p ⊔ q) = space W p ⊔ space W q := by
    unfold space
    rw [← iSup_sup_eq]
    exact iSup_congr fun i => (hW i).map_sup _ _
  change r (space W (p ⊔ q)) + r (space W (p ⊓ q)) ≤ _
  rw [eq]
  exact le_trans (add_le_add le_rfl
    (hr (le_inf (mo inf_le_left) (mo inf_le_right)))) (hm _ _)

theorem weighted {ι : Type*} (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (f : ι → (J → P) → ℝ) (hf : ∀ i ∈ s, Diminishing (f i)) :
    Diminishing (fun p => ∑ i ∈ s, a i * f i p) := by
  intro p q
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  simpa only [mul_add] using mul_le_mul_of_nonneg_left (hf i hi p q) (ha i hi)

variable [Fintype J]

theorem charges {f : (J → P) → ℝ} (h : Diminishing f) (c : J → P → ℝ) :
    Diminishing (fun p => f p + ∑ i, c i (p i)) := by
  intro p q
  have hc : (∑ i, c i ((p ⊔ q) i)) + (∑ i, c i ((p ⊓ q) i)) =
      (∑ i, c i (p i)) + ∑ i, c i (q i) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.sup_apply, Pi.inf_apply]
    rcases le_total (p i) (q i) with h'|h'
    · rw [sup_eq_right.mpr h', inf_eq_left.mpr h', add_comm]
    · rw [sup_eq_left.mpr h', inf_eq_right.mpr h']
  dsimp only
  linarith [h p q]

variable [DecidableEq J] [OrderBot P]

/-- Bottom means an absent column. -/
def active (p : J → P) : Finset J := univ.filter (fun i => ⊥ < p i)

theorem active_sup (p q : J → P) : active (p ⊔ q) = active p ∪ active q := by
  ext i
  simp [active]

theorem active_inf (p q : J → P) : active (p ⊓ q) = active p ∩ active q := by
  ext i
  simp [active]

def Optima (f : (J → P) → ℝ) (Z : Finset J → ℝ) : Prop :=
  ∀ S, IsGLB (f '' {p | active p = S}) (Z S)

variable {f : (J → P) → ℝ} {Z : Finset J → ℝ}

theorem uncross (h : Diminishing f) (hz : Optima f Z) (p q : J → P) :
    Z (active p ∪ active q) + Z (active p ∩ active q) ≤ f p + f q :=
  le_trans (add_le_add ((hz _).1 ⟨_,active_sup p q,rfl⟩)
    ((hz _).1 ⟨_,active_inf p q,rfl⟩)) (h p q)

/-- Infima can be eliminated one at a time. No compactness is used. -/
theorem submodular (h : Diminishing f) (hz : Optima f Z) :
    Diminishing Z := by
  intro S T
  change Z (S ∪ T) + Z (S ∩ T) ≤ Z S + Z T
  apply sub_le_iff_le_add.mp
  apply (hz S).2
  rintro _ ⟨p, hp, rfl⟩
  apply sub_le_comm.mp
  apply (hz T).2
  rintro _ ⟨q, hq, rfl⟩
  change active p = S at hp
  change active q = T at hq
  have he := uncross h hz p q
  rw [hp,hq] at he
  linarith

theorem nested (h : Diminishing f) (hz : Optima f Z) (p q : J → P)
    (hs : active p ⊆ active q) (hp : f p = Z (active p)) (hq : f q = Z (active q)) :
    f (p ⊓ q) = Z (active p) ∧ f (p ⊔ q) = Z (active q) := by
  have h₁ : Z (active p) ≤ f (p ⊓ q) :=
    (hz _).1 ⟨_, (active_inf p q).trans (inter_eq_left.mpr hs), rfl⟩
  have h₂ : Z (active q) ≤ f (p ⊔ q) :=
    (hz _).1 ⟨_, (active_sup p q).trans (union_eq_right.mpr hs), rfl⟩
  constructor <;> linarith [h p q]

theorem nested_unique (h : Diminishing f) (hz : Optima f Z) (p q : J → P)
    (hs : active p ⊆ active q) (hp : f p = Z (active p)) (hq : f q = Z (active q))
    (unique : ∀ x, active x = active p → f x = Z (active p) → x = p) :
    p ≤ q :=
  inf_eq_left.mp (unique _ ((active_inf p q).trans (inter_eq_left.mpr hs))
    (nested h hz p q hs hp hq).1)

end DegreeInvariants.Prices
