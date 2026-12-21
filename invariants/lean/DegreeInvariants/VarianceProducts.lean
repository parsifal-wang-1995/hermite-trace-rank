module

public import DegreeInvariants.VarianceTie

/-!
# Multiplying the number of global maximum likelihood estimates

The same algebraic sample value works for all numbers of independent
four-coordinate blocks. The comparison is over the entire positive
domain of the block product.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Variance
open DegreeInvariants.Eliminant Finset

def Joint {m : ℕ} (T : ℝ) (x : Fin m → Direction) :=
  (∀ i, positive (x i)) ∧ ∀ z : Fin m → Direction, (∀ i, positive (z i)) →
    ∑ i, loss T (x i) ≤ ∑ i, loss T (z i)

variable {T : ℝ} {m : ℕ}

theorem joint_iff (h : 1 ≤ T) (x : Fin m → Direction) :
    Joint T x ↔ ∀ i, Best T (x i) := by
  constructor
  · obtain ⟨u,hu⟩ := exists_best h
    rintro ⟨hp,hx⟩ i
    refine ⟨hp i,fun z hz ↦ ?_⟩
    apply le_trans _ (hu.2 _ hz)
    by_contra! hlt
    exact (hx (fun _ ↦ u) (fun _ ↦ hu.1)).not_gt
      (sum_lt_sum (fun j _ ↦ hu.2 _ (hp j)) ⟨i,mem_univ _,hlt⟩)
  intro h
  exact ⟨fun i ↦ (h i).1,fun y hy ↦ sum_le_sum fun i _ ↦ (h i).2 _ (hy i)⟩

theorem joint_count (h : 1 ≤ T) (m : ℕ) :
    Nat.card {x : Fin m → Direction // Joint T x} =
      Nat.card {x : Direction // Best T x} ^ m := by
  let e : {x : Fin m → Direction // Joint T x} ≃ (Fin m → {x : Direction // Best T x}) :=
    { toFun := fun x i ↦ ⟨x.val i,(joint_iff h x.val).mp x.property i⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).val,(joint_iff h _).mpr (fun i ↦ (y i).property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e,Nat.card_fun,Nat.card_fin]

theorem many_optima :
    ∃ T : ℝ, 14.044300046 < T ∧ T < 14.044300047 ∧
      ∀ m, Nat.card {x : Fin m → Direction // Joint T x} = 4^m := by
  obtain ⟨t,hl,hu,h⟩ := four_optima
  exact ⟨t,hl,hu,fun m ↦ by rw [joint_count (show 1 ≤ t by linarith),h]⟩

end DegreeInvariants.Variance
