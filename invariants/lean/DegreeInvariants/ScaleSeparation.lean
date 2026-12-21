module

public import DegreeInvariants.NearbyRoots

/-!
# A complete list of roots from a finite list of scales

A real family with exactly as many distinct nonzero initial roots
across its scales as the degree bound has no omitted roots. The
corresponding complex roots are distinct and are real precisely when
their leading terms are real.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Polynomial Filter Topology Finset
open scoped ComplexConjugate

def Scaled (k : ℕ) (x : ℂ) (z : ℝ → ℂ) : Prop :=
  Tendsto (fun t : ℝ ↦ (t : ℂ)^k * z t) (𝓝[>] 0) (𝓝 x)

theorem positive_scale : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t :=
  self_mem_nhdsWithin

theorem scale_tends : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

variable {k m : ℕ} {x y : ℂ} {z w : ℝ → ℂ}

theorem Scaled.higher (hz : Scaled k x z) (hk : k < m) : Scaled m 0 z := by
  unfold Scaled
  have h := (scale_tends.pow (m-k)).mul hz
  simpa only [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le,
    zero_pow (Nat.sub_ne_zero_of_lt hk),zero_mul] using h

theorem Scaled.conj' (hz : Scaled k x z) :
    Scaled k (conj x) (fun t ↦ conj (z t)) := by
  unfold Scaled at *
  simpa using hz.conj

theorem Scaled.different (hz : Scaled k x z) (hw : Scaled m y w)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : k ≠ m ∨ x ≠ y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ≠ w t := by
  have aux {i : ℕ} {a b : ℂ} (hf : Scaled i a z) (hg : Scaled i b w) (ne : a ≠ b) :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ≠ w t := by
    filter_upwards [(Tendsto.sub hf hg).eventually_ne (sub_ne_zero.mpr ne)] with t ht
    intro he
    exact ht (by simp [he])
  rcases lt_trichotomy k m with hk|rfl|hk
  · exact aux (hz.higher hk) hw hy.symm
  · exact aux hz hw (h.resolve_left (not_not.mpr rfl))
  exact aux hz (hw.higher hk) hx

/-- Evaluating at two scaled points yields a branch with the chosen
nonzero leading term. -/
theorem initial_branch {p : ℝ → ℂ[X]} {d : ℕ}
    (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), (p t).natDegree ≤ d)
    (k : ℕ) (x y : ℂ) (c : ℝ → ℂ) {a : ℂ}
    (hx : Tendsto (fun t : ℝ ↦ c t * (p t).eval (x / t^k)) (𝓝[>] 0) (𝓝 0))
    (hy : Tendsto (fun t : ℝ ↦ c t * (p t).eval (y / t^k)) (𝓝[>] 0) (𝓝 a))
    (ha : a ≠ 0) :
    ∃ z : ℝ → ℂ, Scaled k x z ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ (p t).roots := by
  let r := fun t : ℝ ↦ (p t).comp (X * C (((t : ℂ) ^ k)⁻¹))
  have hd' : ∀ᶠ t in 𝓝[>] (0 : ℝ), (r t).natDegree ≤ d := by
    filter_upwards [hd,positive_scale] with t ht hp
    simpa [r, natDegree_comp, hp.ne'] using ht
  have he (t : ℝ) (b : ℂ) : (r t).eval b = (p t).eval (b / t^k) := by
    unfold r
    rw [eval_comp, eval_mul, eval_X, eval_C, div_eq_mul_inv]
  obtain ⟨u,hu,hr⟩ := root_branch (c := c) (x := x) (y := y) hd'
    (by simp_rw [he]; exact hx) (by simp_rw [he]; exact hy) ha
  refine ⟨fun t ↦ u t / t^k, hu.congr' ?_, ?_⟩
  · filter_upwards [positive_scale] with t ht
    exact (mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))).symm
  filter_upwards [hr] with t ht
  have hn : p t ≠ 0 := by
    intro eq
    simp [r,eq] at ht
  have hz := isRoot_of_mem_roots ht
  rw [mem_roots hn, IsRoot.def]
  rw [IsRoot.def, he] at hz
  exact hz

variable {I : Type*} [Fintype I] {p : ℝ → ℂ[X]} {L : I → ℕ} {a : I → ℂ}

def Exhausts (p : ℂ[X]) (f : I → ℂ) : Prop :=
  Function.Injective f ∧ p.roots.Nodup ∧ (∀ x, x ∈ p.roots ↔ ∃ i, f i = x)

theorem exhaustive {g : ℂ[X]} (hd : g.natDegree ≤ Fintype.card I) (f : I → ℂ)
    (hi : Function.Injective f) (hr : ∀ i, f i ∈ g.roots) : Exhausts g f := by
  classical
  have hsub : univ.image f ⊆ g.roots.toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact Multiset.mem_toFinset.mpr (hr i)
  have hc : (univ.image f).card = Fintype.card I := (card_image_of_injective _ hi).trans card_univ
  have hle := (card_roots' g).trans hd
  have he := eq_of_subset_of_card_le hsub
    ((Multiset.toFinset_card_le _).trans (hle.trans_eq hc.symm))
  refine ⟨hi,Multiset.toFinset_card_eq_card_iff_nodup.mp ?_, ?_⟩
  · apply le_antisymm (Multiset.toFinset_card_le _)
    rw [← he,hc]
    exact hle
  intro b
  rw [← Multiset.mem_toFinset,← he]
  simp

/-- The leading terms classify real versus nonreal roots, without
assuming that the auxiliary choice of nearby branches is continuous. -/
theorem scaled_complete (hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), (p t).natDegree ≤ Fintype.card I)
    (hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ u ∈ (p t).roots, conj u ∈ (p t).roots)
    (ha : ∀ i, a i ≠ 0) (hs : ∀ i j, i ≠ j → L i ≠ L j ∨ a i ≠ a j)
    (b : I → ℝ → ℂ) (hb : ∀ i, Scaled (L i) (a i) (b i))
    (hr : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), b i t ∈ (p t).roots) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Exhausts (p t) (fun i ↦ b i t) ∧
      ∀ i, (b i t).im = 0 ↔ (a i).im = 0 := by
  have hsep : ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (fun i ↦ b i t) := by
    unfold Function.Injective
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ ↦ h
    exact ((hb i).different (hb j) (ha i) (ha j) (hs i j h)).mono fun _ ht h' ↦ (ht h').elim
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), Exhausts (p t) (fun i ↦ b i t) := by
    filter_upwards [hd,hsep,eventually_all.mpr hr] with t ht hi hm
    exact exhaustive ht (fun i ↦ b i t) hi hm
  refine he.and (eventually_all.mpr ?_)
  intro i
  by_cases h : (a i).im = 0
  · have hh : Scaled (L i) (a i) (fun t ↦ conj (b i t)) :=
      (Complex.conj_eq_iff_im.mpr h) ▸ (hb i).conj'
    have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, conj (b i t) = b j t → i = j := by
      apply eventually_all.mpr
      intro j
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ ↦ hij
      exact (hh.different (hb j) (ha i) (ha j) (hs i j hij)).mono fun _ ht h' ↦ (ht h').elim
    filter_upwards [he,hc,hu,hr i] with t ht hc' ht' hr'
    obtain ⟨j,hj⟩ := (ht.2.2 _).mp (hc' _ hr')
    exact ⟨fun _ ↦ h, fun _ ↦ Complex.conj_eq_iff_im.mp (by
      have eq := ht' j hj.symm
      subst j
      exact hj.symm)⟩
  have hn := (hb i).conj'.different (hb i) (by simp [ha i]) (ha i)
    (Or.inr (Complex.conj_eq_iff_im.not.mpr h))
  filter_upwards [hn] with t ht
  exact ⟨fun h' ↦ (ht (Complex.conj_eq_iff_im.mpr h')).elim, fun h' ↦ (h h').elim⟩

end DegreeInvariants.Covariance
