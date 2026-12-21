module

public import DegreeInvariants.IngletonConvolution

/-!
# From modular lattice ranks to the optimized action

Use a nonnegative sum of monotone modular functions of joins,
one charge per copy, a minimum over retained copies, and then
group by labels. This is the finite minimum in the manuscript.
The hypothesis on modularity applies to dimension or module length.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Ingleton
open Finset

variable {L : Type*} [Lattice L] {f : L → ℝ}

theorem of_modular (hf : Monotone f)
    (h : ∀ a b, f (a⊔b) + f (a⊓b) = f a + f b) : Good f := by
  refine ⟨hf,fun x y ↦ (h x y).le,?_⟩
  intro a b c d
  have hc (x : L) : f (a⊔b⊔x) + f (a⊓b⊔x) ≤ f (a⊔x) + f (b⊔x) := by
    rw [← h (a⊔x) (b⊔x),sup_sup_sup_comm,sup_idem]
    exact add_le_add_right (hf (le_inf (sup_le_sup inf_le_left le_rfl)
      (sup_le_sup inf_le_right le_rfl))) _
  have he : f (c⊔d) + f (a⊓b) ≤ f (a⊓b⊔c) + f (a⊓b⊔d) := by
    rw [← h (a⊓b⊔c) (a⊓b⊔d)]
    exact add_le_add (hf (sup_le_sup le_sup_right le_sup_right))
      (hf (le_inf le_sup_left le_sup_left))
  unfold slack
  linarith only [hc c,hc d,he,h a b]

theorem Good.scale (hf : Good f) {c : ℝ} (hc : 0 ≤ c) : Good (fun x ↦ c*f x) := by
  refine ⟨fun _ _ e ↦ mul_le_mul_of_nonneg_left (hf.mono e) hc,?_,?_⟩
  · intro a b
    simpa only [mul_add] using mul_le_mul_of_nonneg_left (hf.sub a b) hc
  intro a b x y
  simpa only [slack,mul_add,mul_sub] using mul_nonneg hc (hf.ing a b x y)

theorem sum_good {I : Type*} (s : Finset I) (g : I → L → ℝ) (h : ∀ i ∈ s, Good (g i)) :
    Good (fun X ↦ ∑ i ∈ s, g i X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact of_modular monotone_const (fun _ _ ↦ rfl)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

variable {J D : Type*} [DecidableEq J] [DecidableEq D] [Fintype D]

theorem quota_formula {R : Finset D → ℝ} (hr : Good R)
    {charges : D → ℝ} (hc : ∀ i, 0 ≤ charges i)
    (copies : Finset J → Finset D) (hp : ∀ X Y, copies (X∪Y) = copies X ∪ copies Y)
    {extra : Finset J → ℝ} (he : Good extra) :
    Good (fun X ↦ extra X + convolution R charges (copies X)) :=
  he.add ((modular_convolution hr hc).pull copies hp)

theorem optimized_bound {R : Finset D → ℝ} (hr : Good R)
    {charges : D → ℝ} (hc : ∀ i, 0 ≤ charges i)
    (copies : Finset J → Finset D) (hp : ∀ X Y, copies (X∪Y) = copies X ∪ copies Y)
    {extra rank : Finset J → ℝ} (he : Good extra) (h₀ : Good rank)
    {c : ℝ} (ht : 0 < c) (X Y U V : Finset J) :
    0 ≤ c * slack rank X Y U V ∧ c * slack rank X Y U V ≤
      slack (fun S ↦ c * rank S + (extra S + convolution R charges (copies S))) X Y U V := by
  have h := (quota_formula hr hc copies hp he).ing X Y U V
  unfold slack at h ⊢
  exact ⟨mul_nonneg ht.le (h₀.ing X Y U V),by linarith only [h]⟩

end DegreeInvariants.Ingleton
