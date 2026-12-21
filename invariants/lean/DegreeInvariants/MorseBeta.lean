module

public import DegreeInvariants.MorseDifference
public import Mathlib.Algebra.Order.Ring.Int

/-!
# The beta factors of the ordered flag rule

For a proper interval F ⊊ U this is Crapo's beta invariant of (M|U)/F.
The unnormalized endpoint F = U has value rank(U) here. It is useful
for the induction and is never used as a factor of a flag.
-/

@[expose] public section
namespace DegreeInvariants.Morse
open Finset Genus Reciprocal

variable {E : Type} [DecidableEq E] {r : Finset E → ℕ}
  {U F : Finset E} {e : E}

def betaZ (r : Finset E → ℕ) (U F : Finset E) : ℤ :=
  (-1)^(r U+r F) * difference (fun S ↦ (r S : ℤ)) U F

def mass (r : Finset E → ℕ) (U F : Finset E) : ℕ := (betaZ r U F).toNat

private theorem constant_gain {c : ℤ} (he : e ∉ U) (hf : e ∉ F)
    (h : ∀ S ∈ (U \ F).powerset, (r (F ∪ S) : ℤ) - r (insert e (F ∪ S)) = c) :
    difference (fun S ↦ (r S : ℤ)) (insert e U) F =
      difference (fun _ ↦ c) U F := by
  rw [difference_zero _ he hf,difference,difference]
  exact sum_congr rfl fun S hS ↦ by rw [h S hS]

theorem beta_loop (hr : RankAxioms r) (he : e ∈ U) (hf : e ∉ F)
    (h : r (insert e F) = r F) : betaZ r U F = 0 := by
  have hc (S : Finset E) (_ : S ∈ (U.erase e \ F).powerset) :
      (r (F ∪ S) : ℤ) - r (insert e (F ∪ S)) = 0 := by
    rw [dependent_mono hr h subset_union_left,sub_self]
  rw [betaZ,← insert_erase he,constant_gain (notMem_erase _ _) hf hc,difference]
  simp

theorem beta_closed (hr : RankAxioms r) (hp : mass r U F ≠ 0) : Closed r U F := by
  intro e he hf
  by_contra! h
  have hz := beta_loop hr he hf (le_antisymm h (hr.mono (subset_insert _ _)))
  exact hp (by simp [mass,hz])

theorem beta_one (hr : RankAxioms r) (hu : F ⊆ U) (hc : Closed r U F)
    (hk : r F + 1 = r U) : betaZ r U F = 1 := by
  have hd : ¬U ⊆ F := fun h ↦ by have := hr.mono h; omega
  obtain ⟨e,he,hf⟩ := not_subset.mp hd
  have eq : difference (fun S ↦ (r S : ℤ)) U F = -1 := by
    have hz := difference_const (r U : ℤ) (show (U \ F).Nonempty from
      ⟨e,mem_sdiff.mpr ⟨he,hf⟩⟩)
    rw [← sub_zero (difference _ U F),← hz,← difference_sub,difference]
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp
      omega
    intro S hS hn
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hn
    have ha := mem_powerset.mp hS
    obtain ⟨hiu,hif⟩ := mem_sdiff.mp (ha hi)
    have hb := (hc i hiu hif).trans_le
      (hr.mono (insert_subset (mem_union_right _ hi) subset_union_left))
    have hm := hr.mono (union_subset hu (ha.trans sdiff_subset))
    rw [show r (F ∪ S) = r U by omega,sub_self,mul_zero]
  rw [betaZ,eq,← hk,Nat.add_right_comm,pow_succ,pow_add,← mul_pow]
  norm_num

private theorem beta_split (hr : RankAxioms r) (he : e ∉ U) (hf : e ∉ F)
    (hu : r (insert e U) = r U) (hg : r F < r (insert e F)) :
    betaZ r (insert e U) F = betaZ r U F + betaZ r (insert e U) (insert e F) := by
  have hg' : r (insert e F) = r F + 1 := by have := gain_le hr e F; omega
  rw [betaZ,betaZ,betaZ,difference_split _ he hf,hu,hg',← Nat.add_assoc,pow_succ]
  ring

private theorem beta_coloop (hr : RankAxioms r) (he : e ∉ U) (hf : e ∉ F)
    (ht : F ⊆ U) (hu : r U < r (insert e U)) (hn : (U \ F).Nonempty) :
    betaZ r (insert e U) F = 0 := by
  have hc (S : Finset E) (hS : S ∈ (U \ F).powerset) :
      (r (F ∪ S) : ℤ) - r (insert e (F ∪ S)) = -1 := by
    have hb : F ∪ S ⊆ U := union_subset ht ((mem_powerset.mp hS).trans sdiff_subset)
    have h := gain_le hr e (F ∪ S)
    have hm := hr.mono (subset_insert e (F ∪ S))
    have hd : r (insert e (F ∪ S)) ≠ r (F ∪ S) :=
      fun eq ↦ hu.ne' (dependent_mono hr eq hb)
    omega
  rw [betaZ,constant_gain he hf hc,difference_const _ hn,mul_zero]

theorem beta_nonneg (hr : RankAxioms r) (hs : F ⊆ U) : 0 ≤ betaZ r U F := by
  suffices ∀ n : ℕ, ∀ U F : Finset E, F ⊆ U → (U \ F).card ≤ n → 0 ≤ betaZ r U F from
    this _ U F hs le_rfl
  intro n
  induction n with
  | zero =>
    intro U F h ht
    have he : U = F := Subset.antisymm (sdiff_eq_empty_iff_subset.mp
      (card_eq_zero.mp (Nat.eq_zero_of_le_zero ht))) h
    rw [he,betaZ,difference_self,pow_add,← mul_pow]
    norm_num
  | succ n ih =>
    intro U F h ht
    by_cases eq : U = F
    · rw [eq,betaZ,difference_self,pow_add,← mul_pow]
      norm_num
    obtain ⟨e,he,hf⟩ := not_subset.mp (fun hs ↦ eq (Subset.antisymm hs h))
    by_cases h0 : r (insert e F) = r F
    · rw [beta_loop hr he hf h0]
    have hg := lt_of_le_of_ne (hr.mono (subset_insert e F)) (Ne.symm h0)
    have hb : F ⊆ U.erase e := subset_erase.mpr ⟨h,hf⟩
    have hd : (U.erase e \ F).card ≤ n := by
      have he' := card_erase_lt_of_mem (mem_sdiff.mpr ⟨he,hf⟩)
      rw [show U.erase e \ F = (U \ F).erase e by ext; simp [and_assoc]]
      omega
    have hm := hr.mono (erase_subset e U)
    rcases hm.eq_or_lt with hq|hq
    · have d := beta_split hr (notMem_erase e U) hf
        ((congrArg r (insert_erase he)).trans hq.symm) hg
      rw [insert_erase he] at d
      rw [d]
      apply add_nonneg (ih _ _ hb hd)
      apply ih _ _ (insert_subset he h)
      rwa [sdiff_insert,show (U \ F).erase e = U.erase e \ F by ext; simp [and_assoc]]
    by_cases hn : (U.erase e \ F).Nonempty
    · have d := beta_coloop hr (notMem_erase e U) hf hb
        (by rw [insert_erase he]; exact hq) hn
      rw [insert_erase he] at d
      rw [d]
    have ht' : U.erase e ⊆ F := sdiff_eq_empty_iff_subset.mp
      (not_nonempty_iff_eq_empty.mp hn)
    have hF : F = U.erase e := Subset.antisymm hb ht'
    have hc : Closed r U F := by
      intro i hi hn
      have ei : i = e := by
        by_contra hne
        exact hn (ht' (mem_erase.mpr ⟨hne,hi⟩))
      rw [ei]
      exact hg
    rw [beta_one hr h hc (by rw [← insert_erase he,← hF]; have := gain_le hr e F; omega)]
    decide

theorem mass_cast (hr : RankAxioms r) (hs : F ⊆ U) :
    (mass r U F : ℤ) = betaZ r U F := Int.toNat_of_nonneg (beta_nonneg hr hs)

end DegreeInvariants.Morse
