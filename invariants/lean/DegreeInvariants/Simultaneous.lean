module

public import DegreeInvariants.BlockOrigins
public import DegreeInvariants.TightSupports

/-!
# A simultaneous coset model of the observed roots

The geometry enters as the block data, the dimension inequality on
pairs of roots, the comparison on a lifted lattice, and the total
root count. We prove the same bijection models every joint observation.
The conclusion records both equality of individual fibers and degrees.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Projected.Blocks

variable {X B G E J : Type} {C P Q : B → Type} {Y : J → Type}
    [AddCommGroup G] [DecidableEq E]

def relevant (cells : B → Finset E) (r : CoverRank E) : Set B :=
  {b | cells b ⊆ r.least}

/-- For x,y let hit x y be the equations whose exponent differences
all agree on x and y. localW follows from a lattice section supported
on the least tight subsystem. -/
structure Incidence (d : Blocks X B G C P Q) (f : ∀ j, X → Y j) (E : Type) [DecidableEq E] where
  cells : B → Finset E
  ranks : J → CoverRank E
  ideal : ∀ j, d.Closed (relevant cells (ranks j))
  hit : X → X → Finset E
  dimension : ∀ j x y, f j x = f j y → (ranks j).cost (hit x y) ≤ (hit x y).card
  rows : ∀ b x y, cells b ⊆ hit x y →
     d.valP b x = d.valP b y ∧ d.valQ b x = d.valQ b y
  kill : J → AddSubgroup G
  localW : ∀ j x y, (∀ b ∈ relevant cells (ranks j), d.valP b x = d.valP b y) →
    (f j x = f j y ↔ -d.residual x + d.residual y ∈ kill j)

namespace Incidence

variable {d : Blocks X B G C P Q} {f : ∀ j, X → Y j} (t : Incidence d f E)

def parts (j : J) : Set B := relevant t.cells (t.ranks j)

theorem forced (j : J) (x y : X) (e : f j x = f j y) :
    d.Agrees (t.parts j) x y := by
  intro b hb
  have h : t.cells b ⊆ (t.ranks j).least := hb
  exact t.rows b x y (h.trans ((t.ranks j).pair (t.dimension j x y e)))

theorem local_iff (j : J) (x y : X) :
    f j x = f j y ↔ d.SameCode (t.parts j) x y ∧ -d.residual x + d.residual y ∈ t.kill j := by
  rw [← d.compare_ideal (t.parts j) (t.ideal j)]
  constructor
  · intro h
    have ha := t.forced j x y h
    exact ⟨ha,(t.localW j x y (fun b hb ↦ (ha b hb).1)).mp h⟩
  rintro ⟨ha,hg⟩
  exact (t.localW j x y (fun b hb ↦ (ha b hb).1)).mpr hg

variable [∀ b, AddCommGroup (C b)]

/-- The subgroup supported on all earlier branches and the given characters. -/
def kernel (j : J) : AddSubgroup (Code G C) where
  carrier := {z | (∀ b ∈ t.parts j, z.2 b = 0 ∧ z.1 ∈ d.boundary b) ∧ z.1 ∈ t.kill j}
  zero_mem' := ⟨fun b _ ↦ ⟨rfl,(d.boundary b).zero_mem⟩,(t.kill j).zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,h'⟩
    refine ⟨fun b hb ↦ ⟨?_,(d.boundary b).add_mem (hx b hb).2 (hy b hb).2⟩,
      (t.kill j).add_mem h h'⟩
    change x.2 b + y.2 b = 0
    rw [(hx b hb).1,(hy b hb).1,add_zero]
  neg_mem' := by
    rintro x ⟨hx,h⟩
    refine ⟨fun b hb ↦ ⟨?_,(d.boundary b).neg_mem (hx b hb).2⟩,(t.kill j).neg_mem h⟩
    change -x.2 b = 0
    rw [(hx b hb).1,neg_zero]

theorem compare (j : J) (x y : X) :
    f j x = f j y ↔ -d.word x + d.word y ∈ t.kernel j := by
  rw [t.local_iff]
  change _ ↔ (∀ b ∈ t.parts j, -d.branch x b + d.branch y b = 0 ∧
    -d.residual x + d.residual y ∈ d.boundary b) ∧ -d.residual x + d.residual y ∈ t.kill j
  simp only [SameCode,neg_add_eq_zero]

variable [Finite X] [Finite G] [Finite B] [∀ b, Finite (C b)]

theorem simultaneous (hc : Nat.card X = Nat.card (Code G C)) :
    Models f (d.numbering hc) t.kernel :=
  fun j x y ↦ t.compare j x y

theorem image_degrees (hc : Nat.card X = Nat.card (Code G C)) (S : Finset J) :
    degree f S * Nat.card ↥(S.inf t.kernel) = Nat.card X :=
  (t.simultaneous hc).degree_times_fiber S

theorem joint_fibers (hc : Nat.card X = Nat.card (Code G C)) (S : Finset J) (x y : X) :
    observe f S x = observe f S y ↔ -d.word x + d.word y ∈ S.inf t.kernel :=
  (t.simultaneous hc).joint S x y

end Incidence
end DegreeInvariants.Projected.Blocks
