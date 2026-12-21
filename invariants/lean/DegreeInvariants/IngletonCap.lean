module

public import DegreeInvariants.IngletonProjection

/-!
# A quota on one label

Take the direct sum with a private one-element polymatroid of
weight t. Project along the old and new labels together, then
rename the private label to the old label and subtract t.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Ingleton
open Prices Finset

variable {L K : Type*} [Lattice L] [Lattice K] {f g : L → ℝ}

theorem Good.add (hf : Good f) (hg : Good g) : Good (fun x ↦ f x + g x) := by
  refine ⟨fun _ _ h ↦ add_le_add (hf.mono h) (hg.mono h),?_,?_⟩
  · intro x y
    linarith only [hf.sub x y,hg.sub x y]
  intro a b c d
  have h := add_nonneg (hf.ing a b c d) (hg.ing a b c d)
  unfold slack at h ⊢
  linarith only [h]

theorem Good.translate (hf : Good f) (t : ℝ) : Good (fun x ↦ f x - t) := by
  refine ⟨fun _ _ h ↦ sub_le_sub_right (hf.mono h) t,?_,?_⟩
  · intro x y
    linarith only [hf.sub x y]
  intro a b c d
  have h := hf.ing a b c d
  unfold slack at h ⊢
  linarith only [h]

/-- Pullback along unions of groups. Groups need not be disjoint. -/
theorem Good.pull (hf : Good f) (p : K → L) (h : ∀ x y, p (x⊔y) = p x ⊔ p y) :
    Good (fun x ↦ f (p x)) := by
  have hp : Monotone p := fun _ _ he ↦ sup_eq_right.mp ((h _ _).symm.trans
    (congrArg p (sup_eq_right.mpr he)))
  refine ⟨hf.mono.comp hp,?_,?_⟩
  · intro x y
    simp only [h]
    exact (add_le_add le_rfl (hf.mono (le_inf (hp inf_le_left) (hp inf_le_right)))).trans
      (hf.sub _ _)
  intro a b c d
  simpa only [slack,h] using! hf.ing (p a) (p b) (p c) (p d)

def bit (t : ℝ) (b : Bool) := if b then t else 0

theorem bit_good {t : ℝ} (ht : 0 ≤ t) : Good (bit t) := by
  refine ⟨?_,?_,?_⟩
  · intro x y
    cases x <;> cases y <;> simp [bit,ht]
  · intro x y
    cases x <;> cases y <;> simp [bit]
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> simp [slack,bit] <;> linarith

def privateBit (f : L → ℝ) (t : ℝ) (x : L × Bool) := f x.1 + bit t x.2

theorem Good.privateBit {t : ℝ} (hf : Good f) (ht : 0 ≤ t) :
    Good (privateBit f t) :=
  (hf.pull Prod.fst (fun _ _ ↦ rfl)).add ((bit_good ht).pull Prod.snd (fun _ _ ↦ rfl))

variable {J : Type*} [DecidableEq J] {r : Finset J → ℝ}

def cap (e : J) (t : ℝ) (r : Finset J → ℝ) (X : Finset J) :=
  min (r X) (r (X.erase e) + t)

def replace (e : J) (S : Finset J) := (S.erase e, decide (e ∈ S))

theorem replace_union (e : J) (S T : Finset J) :
    replace e (S⊔T) = replace e S ⊔ replace e T := by
  refine Prod.ext (erase_union_distrib _ _ _) ?_
  change decide (e ∈ S ∪ T) = decide (e ∈ S) ⊔ decide (e ∈ T)
  by_cases hs : e ∈ S <;> by_cases ht : e ∈ T <;> simp [hs,ht]

theorem replace_cost (hr : Good r) (e : J) {t : ℝ} (ht : 0 ≤ t) (S : Finset J) :
    project (privateBit r t) ({e},true) t (replace e S) - t = cap e t r S := by
  change min (r (S.erase e ∪ {e}) + bit t (decide (e ∈ S) ⊔ true))
      (r (S.erase e) + bit t (decide (e ∈ S)) + t) - t = _
  by_cases he : e ∈ S
  · simp [he,bit,union_singleton,cap,← min_sub_sub_right]
  have hx : r S ≤ r (insert e S) := hr.mono (subset_insert _ _)
  have hy : r S ≤ r S + t := by linarith
  simp [bit,cap,he,erase_eq_of_notMem,union_singleton,min_eq_left hy,
    min_eq_right (add_le_add_left hx t)]

theorem cap_preserves (hr : Good r) (e : J) {t : ℝ} (ht : 0 ≤ t) :
    Good (cap e t r) := by
  have h := ((projection (hr.privateBit ht) ({e},true) t).translate t).pull
    (replace e) (replace_union e)
  simp only [replace_cost hr e ht] at h
  exact h

end DegreeInvariants.Ingleton
