module

public import DegreeInvariants.LatticeSection
public import DegreeInvariants.Simultaneous

/-!
# Common root labels from lattice and local branch data

The hypotheses describe restricted characters on supports. The
residual torus is finite, and every block has an enumeration of its
reduced solutions for each value of its predecessor parameters.
The BKK and incidence statements are inputs from the manuscript.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Projected

variable {E B I M A X J : Type} [AddCommGroup M] [AddCommGroup A]
    {C : B → Type}

def values (x : X → M →+ A) (W : Set M) (t : X) : W → A := fun w ↦ x t w

theorem values_eq (x : X → M →+ A) (W : Set M) (t u : X) :
    values x W t = values x W u ↔ ∀ m ∈ W, x t m = x u m := by
  exact ⟨fun h m hm ↦ congrFun h ⟨m,hm⟩,fun h ↦ funext fun m ↦ h m m.property⟩

/-- Generic roots as characters. Q is the intersection of a block's
support lattice with the saturated predecessor lattice. -/
structure Catalogue (X I M A B : Type) [AddCommGroup M] [AddCommGroup A]
    (C : B → Type) where
  c : Coordinates I M
  root : A → A
  hr : ∀ t, c.den • root t = t
  x : X → M →+ A
  inj : Function.Injective x
  level : B → ℕ
  pred : B → Set B
  lower : ∀ b a, a ∈ pred b → level a < level b
  block : I → B
  Q : B → Set M
  supported : ∀ b m, m ∈ Q b → c.Sat {i | block i ∈ pred b} m
  number : X → ∀ b, C b
  branches : ∀ b t u, (∀ m ∈ Q b, x t m = x u m) →
    ((∀ i, block i = b → x t (c.v i) = x u (c.v i)) ↔ number t b = number u b)

namespace Catalogue

variable (z : Catalogue X I M A B C)

def lifted (b : B) (t : X) : {i // z.block i = b} → A :=
  fun i ↦ z.x t (z.c.v i)

theorem lifted_eq (b : B) (t u : X) :
    z.lifted b t = z.lifted b u ↔
      ∀ i, z.block i = b → z.x t (z.c.v i) = z.x u (z.c.v i) :=
  ⟨fun h i hi ↦ congrFun h ⟨i,hi⟩,fun h ↦ funext fun j ↦ h j j.property⟩

variable [Fintype I]

def data : Blocks X B ↥(z.c.torsion A) C
    (fun b ↦ {i // z.block i = b} → A) (fun b ↦ z.Q b → A) where
  level := z.level
  pred := z.pred
  lower := z.lower
  residual t := z.c.residual z.root z.hr (z.x t)
  branch := z.number
  valP := z.lifted
  valQ b := values z.x (z.Q b)
  boundary b := z.c.annihilator A (z.Q b)
  localQ := by
    intro b t u h
    rw [values_eq]
    apply z.c.restrict_iff z.root z.hr (z.supported b)
    exact fun i hi ↦ (z.lifted_eq _ _ _).mp (h (z.block i) hi) i rfl
  localP := by
    intro b t u h
    rw [z.lifted_eq]
    exact z.branches b t u ((values_eq _ _ _ _).mp h)
  complete := by
    intro t u h he
    apply z.inj
    apply (z.c.decomposition z.root z.hr).injective
    refine Prod.ext ?_ h
    exact funext fun i ↦ (z.lifted_eq _ _ _).mp (he (z.block i)) i rfl

variable [DecidableEq E]

structure Supports (z : Catalogue X I M A B C) (E J : Type) [DecidableEq E] where
  W : J → Set M
  cells : B → Finset E
  ranks : J → CoverRank E
  ideal : ∀ j b, b ∈ Blocks.relevant cells (ranks j) →
    ∀ a ∈ z.pred b, a ∈ Blocks.relevant cells (ranks j)
  inside : ∀ j m, m ∈ W j →
    z.c.Sat {i | z.block i ∈ Blocks.relevant cells (ranks j)} m
  hit : X → X → Finset E
  incidence : ∀ j t u, (∀ m ∈ W j, z.x t m = z.x u m) →
    (ranks j).cost (hit t u) ≤ (hit t u).card
  rowP : ∀ t u i, cells (z.block i) ⊆ hit t u → z.x t (z.c.v i) = z.x u (z.c.v i)
  rowQ : ∀ t u b, cells b ⊆ hit t u → ∀ m ∈ z.Q b, z.x t m = z.x u m

namespace Supports

variable {z : Catalogue X I M A B C} (s : z.Supports E J)

def outputs (j : J) := values z.x (s.W j)

def comparison : z.data.Incidence s.outputs E where
  cells := s.cells
  ranks := s.ranks
  ideal := s.ideal
  hit := s.hit
  dimension j t u h := s.incidence j t u ((values_eq _ _ _ _).mp h)
  rows := by
    intro b t u hb
    refine ⟨(z.lifted_eq b t u).mpr ?_,(values_eq _ _ _ _).mpr (s.rowQ t u b hb)⟩
    intro i hi
    exact s.rowP t u i (by rwa [hi])
  kill j := z.c.annihilator A (s.W j)
  localW := by
    intro j t u h
    rw [outputs,values_eq]
    apply z.c.restrict_iff z.root z.hr (s.inside j)
    exact fun i hi ↦ (z.lifted_eq _ _ _).mp (h (z.block i) hi) i rfl

variable [∀ b, AddCommGroup (C b)] [Finite B] [∀ b, Finite (C b)] [Finite X]
    [Finite ↥(z.c.torsion A)]

/-- Given the total BKK product, the same equivalence and subgroups
work for every subset and every pair of roots. -/
theorem all_projections (count : Nat.card X = Nat.card (Blocks.Code ↥(z.c.torsion A) C)) :
    ∃ (e : X ≃ Blocks.Code ↥(z.c.torsion A) C)
      (H : J → AddSubgroup (Blocks.Code ↥(z.c.torsion A) C)),
      (∀ S x y, observe s.outputs S x = observe s.outputs S y ↔ -e x + e y ∈ S.inf H) ∧
      (∀ S, degree s.outputs S * Nat.card ↥(S.inf H) = Nat.card X) := by
  have h := s.comparison.simultaneous count
  exact ⟨_,_,h.joint,h.degree_times_fiber⟩

end Supports
end Catalogue
end DegreeInvariants.Projected
