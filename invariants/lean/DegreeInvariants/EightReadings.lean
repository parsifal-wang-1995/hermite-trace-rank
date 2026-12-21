module

public import DegreeInvariants.EightRegions
public import DegreeInvariants.FourValues

/-!
# Identical full and low-order readings, different minimum degrees

Four common six-element bases omit the four pairs of opposite labels.
Each label occurs three times, so one basis always costs at most three
quarters of any total price. The argument uses the actual placed value
subject to the stated tensor rules.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Chamber.Eight
open Module Finset Restriction Diagonal

@[instance_reducible] def rows : Fintype (Dual Bit (Bit × Sign)) :=
  Fintype.ofInjective (fun f : Dual Bit (Bit × Sign) ↦ (f : Bit × Sign → Bit))
    DFunLike.coe_injective

attribute [local instance] rows

def omitPair : Fin 4 → Finset Label := ![{0,4},{1,5},{2,6},{3,7}]
def base (i : Fin 4) := univ \ omitPair i

theorem six : ∀ i, (base i).card = 6 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem common : ∀ b i,
    LinearIndependent Bit (fun j : ↥(base i) ↦ lift (sample b) j.val) := by
  simp only [Fintype.linearIndependent_iff]
  decide +kernel

theorem average (d : Label → ℝ) :
    ∃ i, 8 * (∑ j ∈ base i, d j) ≤ 6 * ∑ j, d j := by
  have e : (∑ i, ∑ j ∈ base i, d j) = 3 * ∑ j, d j := by
    have step (i) : ∑ j ∈ base i, d j = (∑ j, d j) - ∑ j ∈ omitPair i, d j :=
      eq_sub_of_add_eq (sum_sdiff (subset_univ _))
    simp only [step,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num [omitPair,Label,Fin.sum_univ_succ,Finset.sum_pair]
    ring
  by_contra! h
  have lt := sum_lt_sum_of_nonempty univ_nonempty (fun i _ ↦ h i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,e] at lt
  norm_num at lt
  linarith

variable {O : Type} [CommRing O] {g : Integral O} {z : O}

theorem balanced (ι : Bit →+* O) (b : Bool) :
    Balanced (weight g.toGauge (tests ι (lift (sample b)))) univ 6 := by
  classical
  refine ⟨weight_valid _ _,by decide,?_,?_⟩
  · intro A _ ha
    rw [observed_minor]
    split
    next h =>
      have e := h.fintype_card_le_finrank
      rw [finrank_prod,finrank_self,finrank_pi,Fintype.card_fin,Fintype.card_coe] at e
      omega
    rfl
  intro d
  obtain ⟨i,hi⟩ := average d
  refine ⟨base i,subset_univ _,six i,?_,?_⟩
  · rw [observed_minor,ite_eq_left (common b i)]
  simpa [Label] using hi

theorem full (p : Laws g z) (ι : Bit →+* O) (b : Bool) :
    observation p (tests ι (lift (sample b))) univ = Real.sqrt 48 := by
  rw [p.restricted _ univ_nonempty,(balanced ι b).reading]
  norm_num [Label]

theorem local_values (p : Laws g z) (ι : Bit →+* O) :
    (observation p (tests ι (lift (sample false))) bottom)^2 = 12 ∧
    (observation p (tests ι (lift (sample true))) bottom)^2 = 16 := by
  have e : bottom.card = 4 := by decide
  rw [reading_four p ι (distinct false) e,reading_four p ι (distinct true) e]
  have h₁ : Plane (sample false) bottom := by unfold Plane; decide +kernel
  have h₂ : ¬Plane (sample true) bottom := by unfold Plane; decide +kernel
  simp [h₁,h₂]

theorem only_one (p : Laws g z) (ι : Bit →+* O) (S : Finset Label) (hs : S.Nonempty)
    (hc : S.card ≤ 4) :
    observation p (tests ι (lift (sample false))) S ≠
      observation p (tests ι (lift (sample true))) S ↔ S = bottom := by
  constructor
  · intro h
    by_contra bad
    have e := not_not.mp (fun ne ↦ bad ((difference S).mp ne))
    apply h
    by_cases ha : Plane (sample false) S
    · rw [on_plane p ι (distinct false) ha,on_plane p ι (distinct true) (e.mp ha)]
    rw [all_small p ι (distinct false) hs hc ha,
      all_small p ι (distinct true) hs hc (mt e.mpr ha)]
  rintro rfl he
  obtain ⟨h₁,h₂⟩ := local_values p ι
  rw [he] at h₁
  linarith

theorem comparison (p : Laws g z) (ι : Bit →+* O) :
    let Z := fun b ↦ observation p (tests ι (lift (sample b)))
    Z false univ = Z true univ ∧
    (∀ S, S.Nonempty → S.card ≤ 3 → Z false S = Z true S) ∧
    Z false bottom ≠ Z true bottom ∧
    minimum (sample false) univ = 16 ∧ minimum (sample true) univ = 40 :=
  ⟨(full p ι false).trans (full p ι true).symm,blind p ι (distinct false) (distinct true),
    (only_one p ι bottom (by decide) (by decide)).mpr rfl,separation⟩

end DegreeInvariants.Chamber.Eight
