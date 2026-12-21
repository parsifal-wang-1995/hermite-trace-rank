module

public import DegreeInvariants.CosetFibers

/-!
# Compatible labels on overlapping triangular subsystems

A block has a value on the lifted lattice P, parameters on the
overlap Q with earlier blocks, and a local branch number. Once
the parameters agree, comparing P-values amounts to comparing
branch numbers. Under agreement on preceding P-values, comparison
on Q is a quotient of one common residual group G.

These are the two local facts needed from the lattice section and
the finite projected systems. This file proves the global comparison
by induction. No ordering or direct-sum splitting of the overlapping
output subsystems is assumed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Projected

variable {X B G : Type} {C P Q : B → Type} [AddCommGroup G]

/-- The choice of branch numbers is allowed to depend on the value of Q. -/
structure Blocks (X B G : Type) (C P Q : B → Type) [AddCommGroup G] where
  level : B → ℕ
  pred : B → Set B
  lower : ∀ b a, a ∈ pred b → level a < level b
  residual : X → G
  branch : X → ∀ b, C b
  valP : ∀ b, X → P b
  valQ : ∀ b, X → Q b
  boundary : B → AddSubgroup G
  localQ : ∀ b x y, (∀ a ∈ pred b, valP a x = valP a y) →
    (valQ b x = valQ b y ↔ -residual x + residual y ∈ boundary b)
  localP : ∀ b x y, valQ b x = valQ b y →
    (valP b x = valP b y ↔ branch x b = branch y b)
  complete : ∀ x y, residual x = residual y → (∀ b, valP b x = valP b y) → x = y

namespace Blocks

variable (d : Blocks X B G C P Q)

abbrev Code (G : Type) (C : B → Type) := G × (∀ b, C b)

def word (x : X) : Code G C := (d.residual x,d.branch x)

def Closed (I : Set B) : Prop := ∀ b ∈ I, ∀ a ∈ d.pred b, a ∈ I

def Agrees (I : Set B) (x y : X) : Prop :=
  ∀ b ∈ I, d.valP b x = d.valP b y ∧ d.valQ b x = d.valQ b y

def SameCode (I : Set B) (x y : X) : Prop :=
  ∀ b ∈ I, d.branch x b = d.branch y b ∧ -d.residual x + d.residual y ∈ d.boundary b

theorem compare_ideal (I : Set B) (hi : d.Closed I) (x y : X) :
    d.Agrees I x y ↔ d.SameCode I x y := by
  constructor
  · intro e b hb
    obtain ⟨hp,hq⟩ := e b hb
    exact ⟨(d.localP b x y hq).mp hp,
      (d.localQ b x y (fun a ha ↦ (e a (hi b hb a ha)).1)).mp hq⟩
  intro e b hb
  suffices h : ∀ n, ∀ j ∈ I, d.level j = n →
      d.valP j x = d.valP j y ∧ d.valQ j x = d.valQ j y from h _ b hb rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro j hj hn
    have ha (a : B) (haj : a ∈ d.pred j) : d.valP a x = d.valP a y := by
      exact (ih _ ((d.lower j a haj).trans_eq hn) a (hi j hj a haj) rfl).1
    obtain ⟨he,hk⟩ := e j hj
    have hq := (d.localQ j x y ha).mpr hk
    exact ⟨(d.localP j x y hq).mpr he,hq⟩

theorem word_injective : Function.Injective d.word := by
  intro x y h
  have e : d.residual x = d.residual y := congrArg Prod.fst h
  have b : d.branch x = d.branch y := congrArg Prod.snd h
  have hc : d.Closed Set.univ := fun _ _ _ _ ↦ Set.mem_univ _
  have he : d.SameCode Set.univ x y := by
    intro j _
    exact ⟨congrFun b j,by rw [e,neg_add_cancel]; exact (d.boundary j).zero_mem⟩
  exact d.complete x y e fun j ↦ ((d.compare_ideal _ hc x y).mpr he j (Set.mem_univ j)).1

variable [Finite X] [Finite G] [Finite B] [∀ b, Finite (C b)]

def numbering (hc : Nat.card X = Nat.card (Code G C)) : X ≃ Code G C := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite (Code G C)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
  exact Equiv.ofBijective d.word
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨d.word_injective,hc⟩)

theorem numbering_apply (hc : Nat.card X = Nat.card (Code G C)) (x : X) :
    d.numbering hc x = d.word x := rfl

end Blocks
end DegreeInvariants.Projected
