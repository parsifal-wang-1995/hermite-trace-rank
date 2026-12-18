module

public import DegreeInvariants.Threshold
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The three-site action formula from explicit price rules

We exponentiate the placed value divided by the first distance a > 0.
Write u = (1-a)/a and r = exp(-s*v(π)/a). An identity wire at the first
distance then has value equal to its size, and at the second distance its
size to the power u. We only need specializations of integral restriction,
products, and disjoint scalar sums. They are fields of a structure, not
global axioms or an existence claim for all rings.
-/

noncomputable section
open Classical Filter Topology
namespace DegreeInvariants.Three

private theorem remove_linear_loss {x y : ℝ} (hx : 0 ≤ x) (C : ℝ)
    (bound : ∀ n : ℕ, y ^ n ≤ (C * n + 1) * x ^ n) : y ≤ x := by
  by_contra! hxy
  have hy : 0 < y := hx.trans_lt hxy
  have hn := div_nonneg hx hy.le
  have hl := (div_lt_one hy).mpr hxy
  have lim := ((tendsto_self_mul_const_pow_of_lt_one hn hl).const_mul C).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hn hl)
  have lt : C * 0 + 0 < (1 : ℝ) := by simp
  obtain ⟨n,hn'⟩ := (lim.eventually (gt_mem_nhds lt)).exists
  change C * ((n : ℝ) * (x/y)^n) + (x/y)^n < 1 at hn'
  have hi : (C*n+1)*(x/y)^n < 1 := by linarith
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hy _)] at hi
  exact (bound n).not_gt hi

/-- A sum over tensor-power words has only linearly many total weights. -/
theorem sum_of_thresholds {I : Type} [Fintype I] (h : I → ℕ)
    {r X Q : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ X) (hq : 0 ≤ Q)
    (lower : ∀ n b : ℕ,
      Q ^ n * ((Fintype.card (Low h n b) : ℝ) * r ^ b) ≤ X ^ n) :
    Q * (∑ i, r ^ h i) ≤ X := by
  let H := ∑ i, h i
  apply remove_linear_loss hx (H : ℝ)
  intro n
  let words := (Finset.univ : Finset (Fin n → I))
  let levels := Finset.range (H*n+1)
  have maps : ∀ x ∈ words, weight h x ∈ levels := by
    intro x _
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      weight h x ≤ ∑ _ : Fin n, H := Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (x i))
      _ = H*n := by simp [mul_comm]
  have expansion : (∑ i, r ^ h i)^n = ∑ x ∈ words, r ^ weight h x := by
    have he := Fintype.prod_sum (ι := Fin n) (κ := fun _ => I) (fun _ i => r ^ h i)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow_eq_pow_sum, weight] using he
  rw [mul_pow, expansion, ← Finset.sum_fiberwise_of_maps_to' maps (fun b => r ^ b),
    Finset.mul_sum]
  calc
    _ ≤ ∑ _b ∈ levels, X^n := by
      apply Finset.sum_le_sum
      intro b _
      rw [Finset.sum_const, nsmul_eq_mul]
      refine le_trans ?_ (lower n b)
      have hcard : (words.filter (fun x => weight h x = b)).card ≤
          Fintype.card (Low h n b) := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro x hx'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx').2.le⟩
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg hr _))
        (pow_nonneg hq _)
    _ = _ := by simp [levels,nsmul_eq_mul]

variable {O I J k G : Type} [CommRing O] [Field k]

/-- Values of integral arrays with one matrix slice for each index of the
last leg. All finite types are coordinate labels. On an empty format the
extension by zero agrees with the array identities used here. -/
structure Rules (O : Type) [CommRing O] (π : O) (r u : ℝ) where
  val : {I H J : Type} → (J → Matrix I H O) → ℝ
  nonneg : ∀ {I H J : Type} [Fintype I] [Fintype H] [Fintype J]
    (T : J → Matrix I H O), 0 ≤ val T
  mapRight : ∀ {I H B J : Type} [Fintype I] [Fintype H] [Fintype B] [Fintype J]
    (T : J → Matrix I H O) (R : Matrix H B O), val (fun j => T j * R) ≤ val T
  maps : ∀ {I H A B J : Type} [Fintype I] [Fintype H] [Fintype A] [Fintype B] [Fintype J]
    (T : J → Matrix I H O) (L : Matrix A I O) (R : Matrix H B O),
    val (fun j => L * T j * R) ≤ val T
  sourceVal : ∀ {I : Type} [Fintype I] (J : Type) [Fintype J] [Nonempty J] (h : I → ℕ),
    val (source J (fun i => π ^ h i)) = (Fintype.card J : ℝ)^u * ∑ i, r ^ h i
  targetVal : ∀ (J P : Type) [Fintype J] [Fintype P] [Nonempty J] (b : ℕ),
    val (target J P (π ^ b)) =
      (Fintype.card J : ℝ)^u * Fintype.card J * Fintype.card P * r ^ b
  wireVal : ∀ {I J : Type} [Fintype I] [Fintype J] (V : Matrix I J O)
    (G : Type) [Fintype G], val (wire G (copy V)) = val (copy V) * Fintype.card G
  powerVal : ∀ {I J : Type} [Fintype I] [Fintype J] (V : Matrix I J O) (n : ℕ),
    val (copy (power V n)) = val (copy V) ^ n

variable [Fintype I] [Fintype J] [Nonempty J]
  {π : O} {r u : ℝ}

/-- Finite bound from the two integral maps, with no asymptotic loss. -/
theorem branch_bound (p : Rules O π r u) [Group G] [Fintype G] [MulAction G J]
    (tr : ∀ x y : J, ∃ g : G, g • x = y)
    {red : O →+* k} (liftUnits : ∀ x, red x ≠ 0 → IsUnit x)
    {U : Matrix I J O} {h : I → ℕ} (f : FilteredRows G red U h)
    (n b : ℕ) :
    ((Fintype.card J : ℝ)^u)^n * ((Fintype.card (Low h n b) : ℝ) * r^b) ≤
      p.val (copy (scale (fun i => π ^ h i) U)) ^ n := by
  let V := scale (fun i => π ^ h i) U
  obtain ⟨col,L,dec⟩ := threshold_decoders f liftUnits π n b
  have trans : ∀ x y : Fin n → J, ∃ g : Fin n → G, g • x = y := by
    intro x y
    choose a ha using fun j => tr (x j) (y j)
    exact ⟨a,funext ha⟩
  obtain ⟨P,e,he⟩ := label_equiv col trans
  let _ : Fintype P := Fintype.ofInjective
    (fun l => e (Classical.arbitrary (Fin n → J), l))
    (fun _ _ h₀ => congrArg Prod.snd (e.injective h₀))
  obtain ⟨A,B,hAB⟩ := lower_maps (power V n) col (π^b) L dec e he
  have lowVal := p.maps (wire (Fin n → G) (copy (power V n))) A B
  rw [funext hAB, p.targetVal, p.wireVal, p.powerVal] at lowVal
  have card := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_prod] at card
  have card' := congrArg (fun x : ℕ => (x : ℝ)) card
  push_cast at card'
  have wp : (Fintype.card (Fin n → J) : ℝ)^u = ((Fintype.card J : ℝ)^u)^n := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      ← Real.rpow_natCast_mul (by positivity), mul_comm, Real.rpow_mul_natCast (by positivity)]
  rw [wp, mul_assoc _ (Fintype.card (Fin n → J) : ℝ) _, card'] at lowVal
  apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < Fintype.card (Fin n → G) by positivity)).mp
  refine le_trans (le_of_eq ?_) lowVal
  ring

/-- The transitive block formula, in the normalization exp(Π/a). -/
theorem block_price (p : Rules O π r u) (hr : 0 ≤ r)
    [Group G] [Fintype G] [MulAction G J] (tr : ∀ x y : J, ∃ g : G, g • x = y)
    {red : O →+* k} (liftUnits : ∀ x, red x ≠ 0 → IsUnit x)
    {U : Matrix I J O} {h : I → ℕ} (f : FilteredRows G red U h) :
    p.val (copy (scale (fun i => π ^ h i) U)) =
      (Fintype.card J : ℝ)^u * ∑ i, r ^ h i := by
  apply le_antisymm
  · obtain ⟨B,hB⟩ := upper_map U (fun i => π ^ h i)
    rw [← p.sourceVal J h, ← funext hB]
    exact p.mapRight _ _
  · exact sum_of_thresholds h hr (p.nonneg _) (by positivity)
      (branch_bound p tr liftUnits f)

end DegreeInvariants.Three
