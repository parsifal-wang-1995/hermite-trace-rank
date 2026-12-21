module

public import DegreeInvariants.FlatWeights
public import DegreeInvariants.ChainRecovery

/-!
# From one chain reading to the grouped exponent polynomial

Apply the previous two-step formula to the actual multiset of weak
two-step chains, using the scalar formula of ChainRecovery. The total
at t=1 recovers the degree of the specialized Chow form.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Determinant
open Finset Genus Chains

variable {E F R : Type} [DecidableEq E] [Fintype E] [DecidableEq F] [Fintype F] [CommRing R]
    {r : Finset E → ℕ} {s : Finset F → ℕ}

theorem total_weight (hr : RankAxioms r) :
    grouped r (1:R) = (r univ:R) * mobius R r ∅ := by
  rw [two_steps hr,fromPairs,mobius,hr.empty,Nat.sub_zero]
  simp_rw [mul_sum]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [sum_eq_single_of_mem B (mem_univ _)]
  · simp only [subset_refl,ite_true,pairValue,Nat.sub_self,one_pow,sub_self,pow_zero,
      mul_one,empty_subset,true_and,card_empty,Nat.sub_zero]
    split
    · rename_i h
      rw [h]
      ring
    simp
  intro T _ hne
  split
  · rename_i h
    have hc := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm hne⟩)
    simp [pairValue,zero_pow (by omega : T.card - B.card ≠ 0)]
  rfl

def pairs (E : Type) [Fintype E] [DecidableEq E] :
    Finset (Finset E × Finset E) :=
  (univ ×ˢ univ).filter fun p ↦ p.1 ⊆ p.2

def jumps (r : Finset E → ℕ) (p : Finset E × Finset E) : Jumps 2 :=
  fun j ↦ if j = 0 then (p.1.card,r p.1)
    else (p.2.card-p.1.card,r p.2-r p.1)

def observations (r : Finset E → ℕ) : Multiset (Jumps 2) :=
  (pairs E).val.map (jumps r)

def evaluate (rank : ℕ) (t : R) (a : Jumps 2) : R :=
  pairValue rank t (a 0).1 (a 0).2 ((a 0).1+(a 1).1) ((a 0).2+(a 1).2)

theorem group_from_orders (hr : RankAxioms r) (t : R) :
    grouped r t = ((observations r).map (evaluate (r univ) t)).sum := by
  rw [two_steps hr,observations,Multiset.map_map]
  change fromPairs r t = ∑ p ∈ pairs E, (evaluate (r univ) t ∘ jumps r) p
  rw [pairs,sum_filter,sum_product,fromPairs]
  refine sum_congr rfl fun B _ ↦ sum_congr rfl fun T _ ↦ ?_
  split
  · rename_i h
    simp [evaluate,jumps,Nat.add_sub_of_le (hr.mono h),Nat.add_sub_of_le (card_le_card h)]
  rfl

/-- Same ambient parameters in the gap construction, same grouped
exponent polynomial. The ring can be ℤ[X]. -/
theorem action_to_grouped (hr : RankAxioms r) (hs : RankAxioms s)
    (rankEq : r univ = s univ) (d D : ℕ) (hD : 4 < D)
    (h : action d D (observations r) = action d D (observations s)) (t : R) :
    grouped r t = grouped s t := by
  have he := chain_recovery (l := 2) d (D := D) (by omega) h
  rw [group_from_orders hr,group_from_orders hs,rankEq,he]

end DegreeInvariants.Determinant
