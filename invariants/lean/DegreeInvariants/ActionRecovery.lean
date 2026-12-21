module

public import DegreeInvariants.PivotBounds

/-!
# From three-site laws to the inverse on integral matrices

This file proves the price rule, including zero columns. It then
applies the full restriction inverse to the actual placed values.
There is no price formula or Smith computation among the hypotheses.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Diagonal
open Three Finset Restriction Matrix

theorem remove_root_loss {x y C : ℝ}
    (h : ∀ m : ℕ, y * m ≤ x * m + C * Real.sqrt m) : y ≤ x := by
  by_contra! hlt
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C / (y-x)))
  obtain ⟨hn0,hC⟩ := max_lt_iff.mp hn
  rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hC
  have h' := h (n^2)
  rw [Nat.cast_pow,Real.sqrt_sq hn0.le] at h'
  nlinarith only [h',mul_lt_mul_of_pos_right hC hn0]

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I]
  [DecidableEq J] {g : Integral O} {π : O}

theorem Laws.price_rule [Fintype J] [Nonempty J] (p : Laws g π) (V : Matrix I J O) :
    Reads (weight g.toGauge V) univ (simplex univ) (p.val (copy V)) := by
  have hu : Caps g V (fun _ ↦ 1) := ⟨fun _ ↦ one_pos,fun _ _ ↦ g.le_one _⟩
  obtain ⟨A,U,run⟩ := exists_run hu
  constructor
  · rintro _ ⟨d,hd,rfl⟩
    exact p.upper V hd
  intro y hy
  refine remove_root_loss (C := roots (fun _ : J ↦ 1) * Real.sqrt (p.val (copy V))) ?_
  intro m
  exact (run.below hu m (y := y) (fun d hd ↦ hy ⟨d,hd,rfl⟩)).trans (run.upper_total hu p m)

section Map
variable {D : Type} [DecidableEq D] (g : Integral O) (V : Matrix I J O)
    (f : D ↪ J) (S : Finset D) (d : J → ℝ)

/-- Equality with the original prescribed-column minors after reindexing. -/
theorem weight_map :
    weight g.toGauge V (S.map f) = weight g.toGauge (V.submatrix id f) S := by
  classical
  let e := S.equivMap f
  apply le_antisymm
  · refine sup'_le _ _ ?_
    intro a _
    unfold minorValue
    rw [← det_submatrix_equiv_self e]
    exact le_sup' (minorValue g.toGauge (V.submatrix id f) S) (mem_univ (a ∘ e))
  refine sup'_le _ _ ?_
  intro a _
  exact minor_bound g.toGauge V a e

theorem level_map (k : ℕ) :
    level (weight g.toGauge V) (S.map f) d k =
      level (weight g.toGauge (V.submatrix id f)) S (d ∘ f) k := by
  by_cases hk : k ≤ S.card
  · obtain ⟨A,hA,ha⟩ := level_attained (weight g.toGauge V) d (S := S.map f)
      (show k ≤ _ by simpa)
    obtain ⟨B,hB,hb⟩ := level_attained (weight g.toGauge (V.submatrix id f)) (d ∘ f) hk
    apply le_antisymm
    · rw [powersetCard_map] at hA
      obtain ⟨C,hC,rfl⟩ := mem_map.mp hA
      change level _ _ _ _ = weight g.toGauge V (C.map f) *
        ∏ j ∈ S.map f \ C.map f, d j at ha
      rw [ha,weight_map,← map_sdiff,prod_map]
      exact level_le_of_mem hC
    have hm : B.map f ∈ (S.map f).powersetCard k := by
      rw [powersetCard_map]
      exact mem_map.mpr ⟨B,hB,rfl⟩
    rw [hb,← weight_map,show (∏ j ∈ S \ B, (d ∘ f) j) = ∏ j ∈ S.map f \ B.map f, d j by
      rw [← map_sdiff,prod_map]; rfl]
    exact level_le_of_mem hm
  simp [level,hk]

theorem trial_map :
    trial (weight g.toGauge V) (S.map f) d =
      trial (weight g.toGauge (V.submatrix id f)) S (d ∘ f) := by
  simp only [trial,partialSum,card_map,level_map]

end Map

/-- The tensor value on the actual restricted matrix. -/
def observation (p : Laws g π) (V : Matrix I J O) (S : Finset J) : ℝ :=
  Real.sqrt (p.val (copy (V.submatrix id (fun j : ↥S ↦ j.val))))

theorem Laws.restricted (p : Laws g π) (V : Matrix I J O) {S : Finset J} (hs : S.Nonempty) :
    observation p V S = midpointValue (weight g.toGauge V) S := by
  have : Nonempty ↥S := hs.to_subtype
  let f : ↥S ↪ J := Function.Embedding.subtype (fun j ↦ j ∈ S)
  have hf : univ.map f = S := attach_map_val
  have eq : trial (weight g.toGauge V) S '' simplex S =
      trial (weight g.toGauge (V.submatrix id f)) univ '' simplex univ := by
    ext y
    constructor
    · rintro ⟨d,hd,rfl⟩
      refine ⟨d ∘ f,⟨fun j _ ↦ hd.1 _ j.property,?_⟩,?_⟩
      · exact (sum_map univ f d).symm.trans ((congrArg (fun T ↦ ∑ j ∈ T, d j) hf).trans hd.2)
      rw [← trial_map,hf]
    rintro ⟨b,hb,rfl⟩
    let d := fun j ↦ if hj : j ∈ S then b ⟨j,hj⟩ else 0
    have he : d ∘ f = b := by funext j; simp [d,f]
    refine ⟨d,⟨fun j hj ↦ by simp [d,hj,hb.1 ⟨j,hj⟩ (mem_univ _)],?_⟩,?_⟩
    · rw [← hf,sum_map]
      change ∑ i, (d ∘ f) i = _
      rw [he,hb.2]
    have hstep := trial_map g V f univ d
    rw [hf,he] at hstep
    exact hstep
  have h1 := p.price_rule (V.submatrix id f)
  have h2 := infimum_reads (weight_valid g.toGauge V) hs
  unfold Reads at h1 h2
  rw [eq] at h2
  exact congrArg Real.sqrt (h1.unique h2)

/-- The midpoint equivalence from the coordinate laws. No existence of
a global tensor functional is asserted. The two rules can be different. -/
theorem placed_hierarchy {H : Type} [Fintype H] [Nonempty H] {τ : O}
    (p : Laws g π) (r : Laws g τ) (V : Matrix I J O) (W : Matrix H J O) (k : ℕ) :
    (∀ S, S.Nonempty → S.card ≤ k → observation p V S = observation r W S) ↔
      (∀ S : Finset J, S.card ≤ k → weight g.toGauge V S = weight g.toGauge W S) := by
  rw [← exact_matrix_hierarchy]
  exact forall_congr' fun S ↦ forall_congr' fun hs ↦ forall_congr' fun _ ↦ by
    rw [p.restricted _ hs,r.restricted _ hs]

end DegreeInvariants.Diagonal
