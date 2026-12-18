module

public import DegreeInvariants.PrimeBlocks
public import DegreeInvariants.Recovery
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Uniform recovery for large primes

Two inputs of total size at most N have at most N distinct blocks
after cancellation. There is at most one possible singleton block.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants

private theorem num_blocks {T : Finset Block} (c : Block → ℤ) (hc : ∀ i ∈ T, c i ≠ 0)
    {N : ℕ} (budget : ∑ i ∈ T, (c i).natAbs * i.val.card ≤ 2*N) :
    T.card ≤ N := by
  classical
  let z : Block := ⟨{0},Finset.mem_singleton_self _⟩
  have per (i : Block) (hi : i ∈ T) :
      2 ≤ (c i).natAbs * i.val.card + if i = z then 1 else 0 := by
    have ge := Nat.le_mul_of_pos_left i.val.card (Int.natAbs_pos.mpr (hc i hi))
    have hp : 0 < i.val.card := Finset.card_pos.mpr ⟨0,i.property⟩
    have sz : i.val.card = 1 → i = z := by
      intro e
      obtain ⟨a,ha⟩ := Finset.card_eq_one.mp e
      have h : 0 = a := Finset.mem_singleton.mp (ha ▸ i.property)
      exact Subtype.ext (ha.trans (congrArg singleton h.symm))
    split
    · omega
    next ne =>
      have := mt sz ne
      omega
  have bound := Finset.sum_le_sum per
  rw [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_ite_eq'] at bound
  split at bound <;> omega

theorem prime_block_recovery {x : ℝ} {p d N : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hx : 0 < x) (root : x⁻¹ ^ d = p) (large : (2*N) ^ (2^N) < p)
    {A B : Multiset Block} (ha : blockSize A ≤ N) (hb : blockSize B ≤ N)
    (eq : (A.map (mass x)).sum = (B.map (mass x)).sum) : A = B := by
  by_contra ne
  obtain ⟨T,c,hT,hc,cost,zero⟩ := relation_of_collision x ne eq
  have budget := cost.trans (show blockSize A + blockSize B ≤ 2*N by omega)
  have m := num_blocks c hc budget
  have pos := Finset.card_pos.mpr hT
  have bound := SignProduct.collision_bound T c hp hd hx root hT hc zero
  apply large.not_ge
  exact bound.trans ((Nat.pow_le_pow_left budget _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) m)))

/-- With v(π_K) = 1 and e = v(p), scale log(p)/e gives the usual
normalization |p| = 1/p. No upper bound on e or the denominators of
the orders is needed. -/
theorem prime_recovery {p e N : ℕ} (hp : p.Prime) (he : 0 < e)
    (large : (2*N) ^ (2^N) < p) {A B : Multiset Orders}
    (ha : totalSize A ≤ N) (hb : totalSize B ≤ N) :
    midpointAt (Real.log p / e) A = midpointAt (Real.log p / e) B ↔ A = B := by
  refine ⟨fun h => clear_and_recover _ h ?_,fun h => by rw [h]⟩
  intro d hd U V hu hv eq
  refine prime_block_recovery hp (Nat.mul_pos he hd) (Real.exp_pos _) ?_
    large (hu.trans_le ha) (hv.trans_le hb) eq
  rw [← Real.exp_neg,← Real.exp_natCast_mul]
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  apply Eq.trans _ (Real.exp_log pos)
  apply congrArg Real.exp
  push_cast
  field_simp

/-- Scalar check of the exceptional case in the paper. The quadratic
block is realized by X^2 - 2 over ℚ₂. This verifies the collision for
its stated orders, without constructing the local field. -/
theorem small_prime_collision :
    ∃ A B : Multiset Orders, totalSize A = 4 ∧ totalSize B = 3 ∧
      midpointAt (Real.log 2) A = midpointAt (Real.log 2) B := by
  let a : Orders := ⟨{0,3/2},by norm_num⟩
  let b : Orders := ⟨{0},by simp⟩
  have ea : scoreAt (Real.log 2) a = 3/2 := by
    have e : Real.exp (-2 * Real.log 2 * ((3:ℝ)/2)) = 1/8 := by
      rw [show -2 * Real.log 2 * ((3:ℝ)/2) = -((3:ℕ) * Real.log 2) by norm_num; ring,
        Real.exp_neg,Real.exp_natCast_mul,Real.exp_log (by norm_num)]
      norm_num
    rw [neg_mul,neg_mul] at e
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 3/2)).mpr
    norm_num [a,Finset.sum_insert,show (0:ℚ) ≠ 3/2 by norm_num,e]
  have eb : scoreAt (Real.log 2) b = 1 := by simp [scoreAt,b]
  refine ⟨a ::ₘ a ::ₘ 0, b ::ₘ b ::ₘ b ::ₘ 0, ?_, ?_, ?_⟩
  · norm_num [totalSize,a,show (0:ℚ) ≠ 3/2 by norm_num]
  · norm_num [totalSize,b]
  · norm_num [midpointAt,ea,eb]

end DegreeInvariants
