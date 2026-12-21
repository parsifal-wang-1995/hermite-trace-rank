module

public import DegreeInvariants.CellTests
public import Mathlib.Data.Fintype.BigOperators

/-!
# Coding a table by one basis and one neighboring basis per cell

This is a count of possible tables, not a count of all ways of placing
the markers. There may be many marker placements for the same table.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Reconstruction
open Genus Finset

variable {E I J : Type} [DecidableEq E] [Fintype E] [Fintype I] [Fintype J]
    {r : Finset E → ℕ} {M : Frame E I J}

def cap (b : ℕ) := 2 * Nat.sqrt (2 * b)

theorem frame_exists (hr : RankAxioms r) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (M : Frame E I J),
      Good r M ∧ Fintype.card I + Fintype.card J ≤ cap (bases r).card := by
  obtain ⟨X,hX⟩ := has_basis hr
  have hx := mem_bases.mp hX
  have hs := dual_axioms hr
  have hy := hx.dualize hr
  obtain ⟨D,hD,hd⟩ := maximal_reps hr X
  obtain ⟨G,hG,hg⟩ := maximal_reps hs Xᶜ
  obtain ⟨P,hp⟩ := division_exists hr hx hD hd
  obtain ⟨Q,hq⟩ := division_exists hs hy hG hg
  rw [compl_compl] at hq
  refine ⟨↥D,↥G,inferInstance,inferInstance,makeFrame X P Q,
    ⟨hx,hp,hq,fun _ ↦ rfl⟩,?_⟩
  have h₁ := reps_bound hr hx hD
  have h₂ := reps_bound hs hy hG
  rw [bases_dual hr] at h₂
  rw [Fintype.card_coe,Fintype.card_coe,cap,two_mul]
  exact Nat.add_le_add h₁ h₂

abbrev Key (I J : Type) (r : Finset E → ℕ) :=
  ↥(bases r) × (I → ↥(bases r)) × (J → ↥(bases (dual r)))

def keyGrid (r : Finset E → ℕ) (k : Key I J r) (v : Probe I J) :=
  let X := k.1.val
  let U := v.1.biUnion fun i ↦ (k.2.1 i).val \ X
  let W := v.2.biUnion fun j ↦ (k.2.2 j).val \ Xᶜ
  normRank r X ((X \ W) ∪ U)

omit [Fintype I] [Fintype J] in
theorem key_cell (hr : RankAxioms r) {P : Option I → Finset E} {X : Finset E}
    (hx : Basis r X) (hp : Division r Xᶜ P) (i : I) :
    ∃ x ∈ P (some i), ∃ Y : ↥(bases r), Y.val \ X = {x} := by
  obtain ⟨x,h⟩ := hp.nonempty hr i
  have hi : Indep r {x} := by simp [Indep,hp.nonloop hr h]
  exact ⟨x,h,exchange_code hr hx hi (singleton_subset_iff.mpr (hp.sub _ h))⟩

omit [Fintype E] [Fintype I] [Fintype J] in
private theorem singleton_union (f : I → Finset E) (p : I → E) (hf : ∀ i, f i = {p i})
    (U : Finset I) : U.biUnion f = U.image p := by
  ext x
  simp [hf,eq_comm]

theorem coding (hr : RankAxioms r) (h : Good r M) : ∃ k : Key I J r,
    grid r M = keyGrid r k := by
  have hi : Division (dual r) (base M)ᶜᶜ (inCells M) := by simpa using h.inside
  choose p hp Y hY using key_cell hr h.basis h.outside
  choose q hq Z hZ using key_cell (dual_axioms hr) (h.basis.dualize hr) hi
  refine ⟨⟨⟨base M,mem_bases.mpr h.basis⟩,Y,Z⟩,?_⟩
  funext v
  rw [grid_representatives hr h p q hp hq v]
  unfold keyGrid
  dsimp only
  rw [singleton_union _ _ hY, singleton_union _ _ hZ]

variable [DecidableEq I] [DecidableEq J]

theorem card_keys (hr : RankAxioms r) :
    Fintype.card (Key I J r) = (bases r).card^(Fintype.card I + Fintype.card J + 1) := by
  simp [Key,bases_dual hr,pow_add,mul_comm]

def possible (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (r : Finset E → ℕ) := univ.image (fun k : Key I J r ↦ keyGrid r k)

theorem possible_bound (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (hr : RankAxioms r) :
    (possible I J r).card ≤ (bases r).card ^ (Fintype.card I + Fintype.card J + 1) :=
  card_image_le.trans_eq (card_univ.trans (card_keys hr))

theorem possible_mem (hr : RankAxioms r) (h : Good r M) :
    grid r M ∈ possible I J r := by
  obtain ⟨k,hk⟩ := coding hr h
  exact mem_image.mpr ⟨_,mem_univ _,hk.symm⟩

end DegreeInvariants.Reconstruction
