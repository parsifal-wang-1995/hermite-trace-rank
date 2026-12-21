module

public import DegreeInvariants.CellRanks

/-!
# Whole-cell tests and one-representative tests

A table has one entry for each pair of chosen outside and missing
inside classes. These entries suffice to evaluate every labelled rank.
Their values also admit witnesses using just one point per class.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reconstruction
open Genus Finset

abbrev Slots (I J : Type) := Unit ⊕ Option I ⊕ Option J ⊕ Option J
abbrev Frame (E I J : Type) := Slots I J → Finset E
abbrev Probe (I J : Type) := Finset I × Finset J

variable {E I J : Type}

def axis : Slots I J := .inl ()
def outSlot (i : Option I) : Slots I J := .inr (.inl i)
def inSlot (j : Option J) : Slots I J := .inr (.inr (.inl j))
def dualSlot (j : Option J) : Slots I J := .inr (.inr (.inr j))

def base (M : Frame E I J) := M axis
def outCells (M : Frame E I J) (i : Option I) := M (outSlot i)
def inCells (M : Frame E I J) (j : Option J) := M (inSlot j)

variable [DecidableEq E] {r : Finset E → ℕ}
    {P : Option I → Finset E} {Q : Option J → Finset E} {D X S T : Finset E}

def blocks (P : Option I → Finset E) (U : Finset I) :=
  U.biUnion (fun i ↦ P (some i))

def active (U : Finset I) (i : Option I) : Prop := ∃ j ∈ U, some j = i

omit [DecidableEq E] in
theorem active_some {U : Finset I} {i : I} : active U (some i) ↔ i ∈ U := by
  simp [active]

theorem Division.blocks_sub (hp : Division r D P) (U : Finset I) :
    blocks P U ⊆ D := by
  intro x hx
  obtain ⟨i,_,he⟩ := mem_biUnion.mp hx
  exact hp.sub (some i) he

theorem Division.in_blocks (hp : Division r D P) {i : Option I} {x : E}
    (hx : x ∈ P i) (U : Finset I) : x ∈ blocks P U ↔ active U i := by
  rw [blocks,mem_biUnion,active]
  exact ⟨fun ⟨j,hj,he⟩ ↦ ⟨j,hj,hp.unique he hx⟩,
    fun ⟨j,hj,he⟩ ↦ ⟨j,hj,by rwa [he]⟩⟩

variable [Fintype E]

structure Good (r : Finset E → ℕ) (M : Frame E I J) : Prop where
  basis : Basis r (base M)
  outside : Division r (base M)ᶜ (outCells M)
  inside : Division (dual r) (base M) (inCells M)
  dualize : ∀ j, M (dualSlot j) = (inCells M j)ᶜ

def makeFrame (X : Finset E) (P : Option I → Finset E) (Q : Option J → Finset E) :
    Frame E I J :=
  Sum.elim (fun _ ↦ X) (Sum.elim P (Sum.elim Q (fun j ↦ (Q j)ᶜ)))

def probe (M : Frame E I J) (v : Probe I J) :=
  (base M \ blocks (inCells M) v.2) ∪ blocks (outCells M) v.1

def grid (r : Finset E → ℕ) (M : Frame E I J) (v : Probe I J) :=
  normRank r (base M) (probe M v)

variable {M : Frame E I J}

theorem Good.outside_probe (h : Good r M) {i : Option I} {x : E}
    (hx : x ∈ outCells M i) (v : Probe I J) :
    x ∈ probe M v ↔ active v.1 i := by
  have ho := mem_compl.mp (h.outside.sub _ hx)
  rw [probe,mem_union,mem_sdiff,h.outside.in_blocks hx]
  simp [ho]

theorem Good.inside_probe (h : Good r M) {j : Option J} {x : E}
    (hx : x ∈ inCells M j) (v : Probe I J) :
    x ∈ probe M v ↔ ¬active v.2 j := by
  have hi := h.inside.sub _ hx
  have ho : x ∉ blocks (outCells M) v.1 :=
    fun he ↦ mem_compl.mp (h.outside.blocks_sub _ he) hi
  rw [probe,mem_union,mem_sdiff,h.inside.in_blocks hx]
  simp [hi,ho]

variable [Fintype I] [Fintype J]

def tests (M : Frame E I J) (S : Finset E) : Probe I J :=
  (touch (outCells M) S, touch (inCells M) Sᶜ)

theorem probe_tests (hr : RankAxioms r) (h : Good r M) (v : Probe I J) :
    tests M (probe M v) = v := by
  apply Prod.ext
  · change touch _ _ = v.1
    ext i
    rw [mem_touch]
    constructor
    · rintro ⟨x,hx,he⟩
      exact active_some.mp ((h.outside_probe hx v).mp he)
    intro hi
    obtain ⟨x,hx⟩ := h.outside.nonempty hr i
    exact ⟨x,hx,(h.outside_probe hx v).mpr (active_some.mpr hi)⟩
  change touch _ _ = v.2
  ext j
  rw [mem_touch]
  constructor
  · rintro ⟨x,hx,he⟩
    simpa only [mem_compl,h.inside_probe hx,active_some,not_not] using he
  intro hj
  obtain ⟨x,hx⟩ := h.inside.nonempty (dual_axioms hr) j
  exact ⟨x,hx,mem_compl.mpr (fun he ↦ (h.inside_probe hx v).mp he (active_some.mpr hj))⟩

theorem grid_at (hr : RankAxioms r) (h : Good r M) {v : Probe I J}
    (hs : tests M S = v) : grid r M v = normRank r (base M) S := by
  have he := (probe_tests hr h v).trans hs.symm
  exact normalize hr h.outside h.inside (congrArg Prod.fst he) (congrArg Prod.snd he)

omit [Fintype E] in
theorem touch_reps (h : Division r D P) (p : I → E)
    (hp : ∀ i, p i ∈ P (some i)) (U : Finset I) : touch P (U.image p) = U := by
  ext i
  rw [mem_touch]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    have e := Option.some.inj (h.unique hx (hp j))
    exact e.symm ▸ hj
  exact fun hi ↦ ⟨p i,hp i,mem_image_of_mem p hi⟩

theorem grid_representatives (hr : RankAxioms r) (h : Good r M)
    (p : I → E) (q : J → E) (hp : ∀ i, p i ∈ outCells M (some i))
    (hq : ∀ j, q j ∈ inCells M (some j)) (v : Probe I J) :
    grid r M v = normRank r (base M) ((base M \ v.2.image q) ∪ v.1.image p) := by
  apply grid_at hr h
  have ho (x) (hx : x ∈ base M) : x ∉ v.1.image p := by
    intro he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    exact mem_compl.mp (h.outside.sub _ (hp i)) hx
  apply Prod.ext
  · exact (h.outside.touch_eq (S := (base M \ v.2.image q) ∪ v.1.image p) (T := v.1.image p)
      (fun x hx ↦ by simp [mem_compl.mp hx])).trans (touch_reps h.outside p hp v.1)
  exact (h.inside.touch_eq (S := ((base M \ v.2.image q) ∪ v.1.image p)ᶜ) (T := v.2.image q)
    (fun x hx ↦ by simp [hx,ho x hx])).trans (touch_reps h.inside q hq v.2)

end DegreeInvariants.Reconstruction
