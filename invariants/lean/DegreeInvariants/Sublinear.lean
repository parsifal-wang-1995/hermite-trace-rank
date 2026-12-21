module

public import DegreeInvariants.GenusBound

/-!
# An explicit little-o estimate

For every multiplier k, once B ≥ (128(k+1))^4 the sufficient genus
satisfies k * bound B < B. The fourth root is used just to give
an elementary threshold for the limit.
-/

@[expose] public section
namespace DegreeInvariants.Reconstruction
open Genus Finset

private theorem lower_fourth {m b : ℕ} (h : m^4 ≤ b) : m ≤ b.sqrt.sqrt := by
  rw [Nat.le_sqrt',Nat.le_sqrt']
  rwa [← pow_mul]

private theorem upper_fourth (b : ℕ) : b < (b.sqrt.sqrt+1)^4 := by
  have hl := Nat.lt_succ_sqrt' b
  have hu := Nat.lt_succ_sqrt' b.sqrt
  have h : b.sqrt + 1 ≤ (b.sqrt.sqrt+1)^2 := hu
  apply hl.trans_le
  rw [show 4 = 2*2 by decide,pow_mul]
  exact Nat.pow_le_pow_left h _

theorem coarse_bound {b : ℕ} (hb : 1 ≤ b) :
    bound b ≤ 117 * b.sqrt.sqrt^3 := by
  let m := b.sqrt.sqrt
  have hm : 1 ≤ m := lower_fourth (by simpa using hb)
  have hm' : m+1 ≤ 2*m := by omega
  have hu : b ≤ (m+1)^4 := (upper_fourth b).le
  have hc : cap b ≤ 16*m^2 := by
    have h₁ : 2*b ≤ (8*m^2)^2 := by
      calc
        _ ≤ 2*(2*m)^4 := Nat.mul_le_mul_left 2 (hu.trans (Nat.pow_le_pow_left hm' _))
        _ ≤ _ := by ring_nf; omega
    unfold cap
    have h₂ := Nat.sqrt_lt'.mpr
      (show 2*b < (8*m^2+1)^2 by nlinarith)
    omega
  have hbase : 2*b ≤ 2^(1+4*m) := by
    rw [pow_add, pow_one, mul_comm 4, pow_mul]
    exact Nat.mul_le_mul_left 2
      (hu.trans (Nat.pow_le_pow_left (show m+1 ≤ 2^m from Nat.lt_two_pow_self) _))
  have hlog : testsNeeded b ≤ 1+(1+4*m)*cap b := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_one,pow_mul]
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase _)
  have hm₂ : 1 ≤ m^3 := Nat.one_le_pow 3 m hm
  have hm₃ : m^2 ≤ m^3 := Nat.pow_le_pow_right hm (by decide)
  calc
    _ ≤ (3+4*m) * cap b + 5 := by unfold bound; nlinarith
    _ ≤ (3+4*m) * (16*m^2) + 5 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _
    _ ≤ 117*m^3 := by nlinarith

/-- Explicit epsilon-free form of bound(B) = o(B). -/
theorem sublinear (k b : ℕ) (h : (128*(k+1))^4 ≤ b) : k * bound b < b := by
  let m := b.sqrt.sqrt
  have hm : 128*(k+1) ≤ m := lower_fourth h
  have hm' : 0 < m := by omega
  have he : m^4 ≤ b := by
    rw [show 4 = 2*2 by decide,pow_mul]
    exact Nat.le_sqrt'.mp (Nat.le_sqrt'.mp le_rfl)
  have hb : 1 ≤ b := le_trans (show 0 < m^4 by positivity) he
  calc
    _ ≤ k * (117*m^3) := Nat.mul_le_mul_left _ (coarse_bound hb)
    _ = (k*117)*m^3 := by ring
    _ < m*m^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    _ = m^4 := by ring
    _ ≤ b := he

/-- Problem 5.8 of arXiv:2402.06845 with an explicit function of B. -/
theorem problem_5_8 :
    (∀ k : ℕ, ∃ N, ∀ b ≥ N, k * bound b < b) ∧
    ∀ {E F : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
      {r : Finset E → ℕ} {s : Finset F → ℕ}, RankAxioms r → RankAxioms s →
      tutte (Fin (bound (bases r).card)) r = tutte (Fin (bound (bases r).card)) s →
      Isomorphic r s :=
  ⟨fun k ↦ ⟨_,fun b h ↦ sublinear k b h⟩,fun hr hs h ↦ reconstruction hr hs le_rfl h⟩

end DegreeInvariants.Reconstruction
