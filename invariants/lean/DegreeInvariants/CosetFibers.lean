module

public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin

/-!
# Uniform fibers from simultaneous coset partitions

For arbitrary finite observations, a common labelling of the inputs
by a finite abelian group induces one subgroup for every joint fiber.
We give actual equivalences of finite sets, including the empty view.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Projected

variable {X G J : Type*} {Y : J → Type*} [AddCommGroup G]

def observe (f : ∀ j, X → Y j) (S : Finset J) (x : X) : ∀ j : S, Y j :=
  fun j ↦ f j x

theorem observe_eq (f : ∀ j, X → Y j) (S : Finset J) (x y : X) :
    observe f S x = observe f S y ↔ ∀ j ∈ S, f j x = f j y := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j,hj⟩
  intro h
  exact funext fun j ↦ h j j.property

/-- Equality of each output is equality in a quotient, for the same input labelling. -/
def Models (f : ∀ j, X → Y j) (e : X ≃ G) (K : J → AddSubgroup G) : Prop :=
  ∀ j x y, f j x = f j y ↔ -e x + e y ∈ K j

variable {f : ∀ j, X → Y j} {e : X ≃ G} {K : J → AddSubgroup G}

theorem Models.joint (h : Models f e K) (S : Finset J) (x y : X) :
    observe f S x = observe f S y ↔ -e x + e y ∈ S.inf K := by
  unfold Models at h
  simp only [observe_eq,Finset.inf_eq_iInf,AddSubgroup.mem_iInf,h]

def Models.fiber (h : Models f e K) (S : Finset J) (x : X) :
    {y // observe f S y = observe f S x} ≃ ↥(S.inf K) :=
  (e.trans (Equiv.addLeft (-e x))).subtypeEquiv fun y ↦ by
    rw [eq_comm]
    exact h.joint S x y

def Models.split (h : Models f e K) (S : Finset J) :
    X ≃ (Set.range (observe f S)) × ↥(S.inf K) := by
  refine (Equiv.sigmaFiberEquiv (Set.rangeFactorization (observe f S))).symm.trans
    (Equiv.sigmaEquivProdOfEquiv fun y ↦ ?_)
  let x := Classical.choose y.property
  have hx : observe f S x = y.val := Classical.choose_spec y.property
  refine Equiv.trans ?_ (h.fiber S x)
  refine (Equiv.refl X).subtypeEquiv fun z ↦ ?_
  rw [Subtype.ext_iff]
  change observe f S z = y.val ↔ observe f S z = observe f S x
  rw [hx]

def degree (f : ∀ j, X → Y j) (S : Finset J) : ℕ := Nat.card (Set.range (observe f S))

theorem Models.degree_times_fiber (h : Models f e K) (S : Finset J) :
    degree f S * Nat.card ↥(S.inf K) = Nat.card X := by
  rw [← Nat.card_congr (h.split S).symm,Nat.card_prod]
  rfl

theorem Models.degree_times_subgroup (h : Models f e K) (S : Finset J) :
    degree f S * Nat.card ↥(S.inf K) = Nat.card G :=
  (h.degree_times_fiber S).trans (Nat.card_congr e)

theorem Models.fiber_size (h : Models f e K) (S : Finset J) (x : X) :
    Nat.card {y // observe f S y = observe f S x} = Nat.card ↥(S.inf K) :=
  Nat.card_congr (h.fiber S x)

end DegreeInvariants.Projected
