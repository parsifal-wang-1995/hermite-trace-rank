module

public import ATG.Profiles
public import ATG.Diagonal

/-!
# Applying the interval proof to reductions of an actual module

The profile may live on any lattice of inputs. The module U x t
describes x at level t before reduction. For a concrete lattice x,
scale it by an element of order -t.
-/

@[expose] public section
noncomputable section
namespace ATG.Profile
open IsLocalRing

variable {K : Type*} [Field K] {I X : Type*} [Fintype I] [Nonempty I] [Lattice X]

theorem diagonal_of_reductions (O : ValuationSubring K)
    (a : Profile (ResidueField O) I X) (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    {b : ℝ} (hb : 0 ≤ b) (D : levels p → X → X)
    (hm : ∀ c, Monotone (D c)) (hj : ∀ c x y, D c (x ⊔ y) = D c x ⊔ D c y)
    (U : X → ℝ → Submodule O (I → K))
    (ha : ∀ x t, a.subspace x t = Residue.reduce O (U x t))
    (d : levels p → I → K)
    (hd : ∀ c i, c.val ≤ p i ↔ 1 ≤ O.valuation (d c i))
    (hu : ∀ c x t, ∀ v ∈ U x t, (fun i ↦ d c i * v i) ∈ U (D c x) t) :
    Bound (a.upper p b) (a.lower p b) (interval a.size D (fun c ↦ c.val)) := by
  apply a.diagonal_bound p hp hb D hm hj
  intro c x t
  rw [ha, ha]
  exact Residue.diagonal_transfer O _ _ (d c) _ (hd c) (hu c x t)

end ATG.Profile
