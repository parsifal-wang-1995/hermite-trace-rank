module

public import DegreeInvariants.TableCounts
public import Mathlib.Data.Nat.Log

/-!
# A sublinear bound in the number of bases

The finite inequality underlying Problem 5.8 of arXiv:2402.06845.
For B bases use u = 2 floor(sqrt(2B)). A genus of
2(u+2) + ceil(log₂(2(2B)^u)) suffices, uniformly in the ground set.
-/

@[expose] public section
namespace DegreeInvariants.Reconstruction
open Finset Genus

def testsNeeded (b : ℕ) := Nat.clog 2 (2 * (2*b)^cap b)
def bound (b : ℕ) := 2 * (cap b + 2) + testsNeeded b

theorem cap_exponential (b : ℕ) : b ≤ 2^cap b := by
  rw [cap,two_mul,pow_add]
  have ht := Nat.lt_succ_sqrt (2*b)
  have he : (Nat.sqrt (2*b)).succ ≤ 2 ^ Nat.sqrt (2*b) := Nat.lt_two_pow_self
  exact (show b ≤ 2*b by omega).trans (ht.le.trans (Nat.mul_le_mul he he))

theorem support_limit {b a : ℕ} (hb : 1 ≤ b) (ha : a ≤ cap b) :
    2 * b^(a+1) ≤ 2^testsNeeded b := by
  apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) (2*(2*b)^cap b))
  rw [pow_succ,mul_comm (b^a),mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (cap_exponential b) (Nat.pow_le_pow_right hb ha))

variable {E F G : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    [Fintype G] {r : Finset E → ℕ} {s : Finset F → ℕ}

theorem matching_bound (hr : RankAxioms r) (hs : RankAxioms s)
    (hf : r univ = s univ) (hg : bound (bases r).card ≤ Fintype.card G)
    (hm : Match G r s) : Isomorphic r s := by
  classical
  have ht : 0 < Fintype.card G := by unfold bound at hg; omega
  let := Fintype.card_pos_iff.mp ht
  obtain ⟨I,J,iI,iJ,M,hM,hc⟩ := frame_exists hr
  have hp : 1 ≤ (bases r).card := card_pos.mpr (has_basis hr)
  refine table_count hr hs hM hm.transfer hm.ground hf (hm.nbases hf)
    (support_limit hp hc) (fun q hq ↦ hm.fewer ?_)
  simp only [Slots,Fintype.card_sum,Fintype.card_option,Fintype.card_unit,Fintype.card_fin]
  unfold bound at hg
  omega

/-- Reconstruction from equal genus Tutte polynomials. The two matroids
may use distinct finite types and no hypothesis on their ranks,
simplicity, connectedness or representability is required. -/
theorem reconstruction (hr : RankAxioms r) (hs : RankAxioms s)
    {g : ℕ} (hg : bound (bases r).card ≤ g)
    (h : tutte (Fin g) r = tutte (Fin g) s) : Isomorphic r s := by
  have hp : 0 < g := by unfold bound at hg; omega
  let : Nonempty (Fin g) := ⟨⟨0,hp⟩⟩
  obtain ⟨hm,hf⟩ := match_of_tutte hr hs h
  exact matching_bound hr hs hf (by rwa [Fintype.card_fin]) hm

end DegreeInvariants.Reconstruction
