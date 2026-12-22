module

public import ATG.Profiles

/-!
# Endpoint conditions and the estimate for one path

The initial graded space is full throughout an open interval and the
terminal space is zero there. Composition permits independent choices
of intermediate lattices for each tuple. Taking separate infima over
admissible costs is valid because the tuple set is finite.
-/

@[expose] public section
noncomputable section
namespace ATG
open Finset MeasureTheory
open scoped Classical

variable {K : Type*} [Field K] {I J : Type*} {X Y : Type*} [Lattice X] [Lattice Y]

def projectedTopEquiv (K : Type*) [Field K] (P : I → Prop) :
    ↥(proj (⊤ : Space K I) P) ≃ₗ[K] (Subtype P → K) where
  toFun x i := x.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y :=
    let f : I → K := fun i ↦ if hi : P i then y ⟨i,hi⟩ else 0
    ⟨mask K P f,Submodule.mem_map.mpr ⟨f,Submodule.mem_top,rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨x,hx⟩ := x
    obtain ⟨y,_,rfl⟩ := Submodule.mem_map.mp hx
    funext i
    by_cases h : P i <;> simp [mask_apply,h]
  right_inv y := by
    funext i
    simp [mask_apply,i.property]

variable [Fintype I] [Fintype J]

theorem dim_proj_top (K : Type*) [Field K] (P : I → Prop) [DecidablePred P] :
    dim (proj (⊤ : Space K I) P) = ∑ i, if P i then 1 else 0 := by
  unfold dim
  rw [(projectedTopEquiv K P).finrank_eq, Module.finrank_pi, Fintype.card_subtype, sum_boole]

theorem high_top (K : Type*) [Field K] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    high p (⊤ : Space K I) = ∑ i, p i := by
  unfold high
  simp_rw [dim_proj_top]
  simpa only [mul_one] using threshold_sum p hp p (fun i ↦ ⟨i,rfl⟩) (fun _ ↦ 1)

theorem low_bot (K : Type*) [Field K] (p : I → ℝ) :
    low p (⊥ : Space K I) = 0 := by
  have h (P : I → Prop) : keep (⊥ : Space K I) P = ⊥ :=
    bot_unique (fun _ hx ↦ hx.1)
  simp [low,h]

variable {C : Type} [Fintype C] {R : C → X → Y → ℝ → Prop}
    {a : Profile K I X} {a' : Profile K J Y} {p : I → ℝ} {q : J → ℝ} {b : ℝ}

theorem path_sum (H : Bound (a.upper p b) (a'.lower q b) R) (hb : 0 ≤ b)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (x : X) (y : Y)
    (hx : ∀ t ∈ Set.Ioo 0 b, a.subspace x t = ⊤)
    (hy : ∀ t ∈ Set.Ioo 0 b, a'.subspace y t = ⊥)
    (e : C → ℝ) (he : ∀ c, R c x y (e c)) : b ≤ ∑ c, e c := by
  have start : b ≤ a.upper p b x := by
    have h : (∫ _ in (0:ℝ)..b, (1:ℝ)) ≤ a.upper p b x := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hb intervalIntegrable_const
        (a.high_level p x).intervalIntegrable
      intro t ht
      rw [hx t ht, high_top _ p hp,h1]
    simpa using h
  have stop : a'.lower q b y ≤ 0 := by
    have h : a'.lower q b y ≤ ∫ _ in (0:ℝ)..b, (0:ℝ) := by
      apply intervalIntegral.integral_mono_on_of_le_Ioo hb
        (a'.low_level q y).intervalIntegrable intervalIntegrable_const
      intro t ht
      rw [hy t ht, low_bot]
    simpa using h
  linarith only [H.finish x y e he,start,stop]

/-- Some tuple has its *infimum* at least the average required cost.
The hypothesis allows a subset of the admissible path costs for each tuple. -/
theorem one_path [Nonempty C] (H : Bound (a.upper p b) (a'.lower q b) R)
    (hb : 0 ≤ b) (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (x : X) (y : Y)
    (hx : ∀ t ∈ Set.Ioo 0 b, a.subspace x t = ⊤)
    (hy : ∀ t ∈ Set.Ioo 0 b, a'.subspace y t = ⊥)
    (costs : C → Set ℝ) (hne : ∀ c, (costs c).Nonempty)
    (he : ∀ c e, e ∈ costs c → ∃ u v, x ≤ u ∧ v ≤ y ∧ R c u v e) :
    ∃ c, b / Fintype.card C ≤ sInf (costs c) := by
  by_contra hh
  have small (c : C) : ∃ e ∈ costs c, e < b / Fintype.card C :=
    exists_lt_of_csInf_lt (hne c) (lt_of_not_ge fun h ↦ hh ⟨c,h⟩)
  choose e hm hlt using small
  have hsum := sum_lt_sum_of_nonempty univ_nonempty (fun c _ ↦ hlt c)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ b
    (Nat.cast_pos.mpr Fintype.card_pos).ne'] at hsum
  apply hsum.not_ge
  apply path_sum H hb hp h1 x y hx hy e
  intro c
  obtain ⟨u,v,hu,hv,r⟩ := he c (e c) (hm c)
  exact H.enlarge _ _ _ _ _ hv (H.restrict _ _ _ _ _ hu r)

end ATG
