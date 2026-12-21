module

public import DegreeInvariants.BinaryPowers

/-!
# Inverting the degree table at any two powers with nonintegral ratio

Remove the common factor from the two powers. Modulo the reduced lower
power, the empty-set term in the restriction factor is a unit. Modulo
the original upper power, the contraction factor of a flat is a unit.
-/

@[expose] public section
namespace DegreeInvariants.Reciprocal
open Finset Genus

variable {E : Type} [DecidableEq E] {r r' : Finset E → ℕ} {F : Finset E} {a b : ℕ}

theorem inside_coprime (hr : RankAxioms r) (hl : Loopless r) (F : Finset E)
    (h : a.Coprime b) (ha : a ≠ 1) : inside a b r F ≠ 0 := by
  let _ := ZMod.nontrivial_iff.mpr ha
  have he : ((inside a b r F : ℤ) : ZMod a) = (b:ZMod a)^(r F) := by
    unfold inside
    push_cast
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp [hr.empty]
    intro A _ hA
    obtain ⟨x,hx⟩ := ne_empty_iff_nonempty.mp hA
    have hp : 1 ≤ r A := (hl x).symm.trans_le (hr.mono (singleton_subset_iff.mpr hx))
    rw [ZMod.natCast_self,zero_pow (by omega : r A ≠ 0)]
    simp
  intro e
  rw [e,Int.cast_zero] at he
  exact (((ZMod.isUnit_iff_coprime b a).mpr h.symm).pow _).ne_zero he.symm

theorem inside_scale (hr : RankAxioms r) (F : Finset E) (u v c : ℕ) :
    inside (u*c) (v*c) r F = (c:ℤ)^(r F) * inside u v r F := by
  rw [inside,inside,mul_sum]
  apply sum_congr rfl
  intro A hA
  have he : r A + (r F - r A) = r F := Nat.add_sub_of_le (hr.mono (mem_powerset.mp hA))
  rw [Nat.cast_mul,Nat.cast_mul,mul_pow,mul_pow]
  conv_rhs => lhs; rw [← he,pow_add]
  ring

theorem inside_ne (hr : RankAxioms r) (hl : Loopless r) (F : Finset E)
    (ha : 0 < a) (hd : ¬ a ∣ b) : inside a b r F ≠ 0 := by
  obtain ⟨g,u,v,hg,h,hu,hv⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hn : u ≠ 1 := by
    intro he
    apply hd
    rw [hu,hv,he,one_mul]
    exact dvd_mul_left _ _
  rw [hu,hv,inside_scale hr]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hg.ne')) (inside_coprime hr hl F h hn)

variable [Fintype E]

theorem outside_ne (hr : RankAxioms r) (hf : Flat r F) (hb : b ≠ 1) :
    outside b r F ≠ 0 := by
  let _ := ZMod.nontrivial_iff.mpr hb
  have he : ((outside b r F : ℤ) : ZMod b) = (-1:ZMod b)^F.card := by
    unfold outside
    push_cast
    rw [sum_eq_single_of_mem F (mem_filter.mpr ⟨mem_univ _,subset_rfl⟩)]
    · simp
    intro S hS hne
    have h := (mem_filter.mp hS).2
    obtain ⟨x,hx,hn⟩ := (ssubset_iff_of_subset h).mp (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm hne⟩)
    have he := (hf x hn).trans_le (hr.mono (insert_subset hx h))
    rw [ZMod.natCast_self,zero_pow (by omega : r S - r F ≠ 0),mul_zero]
  intro e
  rw [e,Int.cast_zero] at he
  exact (show IsUnit ((-1:ZMod b)^F.card) from isUnit_one.neg.pow _).ne_zero he.symm

theorem support_two (hr : RankAxioms r) (hl : Loopless r) (F : Finset E)
    (ha : 0 < a) (hab : a < b) (hd : ¬ a ∣ b) :
    transform (twoCosts a b r) F ≠ 0 ↔ Flat r F := by
  rw [two_factor _ _ hr]
  by_cases h : Flat r F
  · exact iff_of_true (mul_ne_zero (by simp) (mul_ne_zero (by simp)
      (mul_ne_zero (outside_ne hr h (by omega)) (inside_ne hr hl F ha hd)))) h
  simp [outside_of_nonflat _ hr h,h]

/-- For arbitrary finite loopless matroids, equality of the labelled
degree tables at two powers with nonintegral ratio is equivalent
to equality of every subset rank. -/
theorem two_power_recovery (hr : RankAxioms r) (hl : Loopless r)
    (hs : RankAxioms r') (hk : Loopless r') (ha : 0 < a) (hab : a < b) (hd : ¬ a ∣ b) :
    twoCosts a b r = twoCosts a b r' ↔ r = r' := by
  constructor
  · intro h
    apply flats_determine hr hs
    intro F
    rw [← support_two hr hl F ha hab hd,← support_two hs hk F ha hab hd,h]
  exact fun h ↦ congrArg _ h

theorem support_iff_flat (hr : RankAxioms r) (hl : Loopless r) (F : Finset E) :
    transform (binary r) F ≠ 0 ↔ Flat r F :=
  support_two hr hl F (by decide) (by decide) (by decide)

theorem binary_recovery (hr : RankAxioms r) (hl : Loopless r)
    (hs : RankAxioms r') (hk : Loopless r') :
    binary r = binary r' ↔ r = r' :=
  two_power_recovery hr hl hs hk (by decide) (by decide) (by decide)

end DegreeInvariants.Reciprocal
