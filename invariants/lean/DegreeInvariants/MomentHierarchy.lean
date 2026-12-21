module

public import DegreeInvariants.PositiveMoment

/-!
# The hierarchy from one local moment of each bilinear form
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.RandomModulus
open Finset Restriction

variable {q n m : ℕ} {t : ℝ} {d e : ℕ → ℕ} {J : Type*} {w v : Finset J → ℝ}

theorem series_constant (hq : 2 ≤ q) (ht : 0 < t) (hu : t < 1) (r n : ℕ) :
    series q t (fun _ ↦ r) n = series q t (fun _ ↦ r) 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : Stable (fun _ ↦ r) 0 := fun _ _ ↦ rfl
    rw [series_drop hq ht hu h]
    exact congrArg (fun y ↦ 1 + t/(q:ℝ)^r * y) ih

theorem series_extend (hq : 2 ≤ q) (ht : 0 < t) (hu : t < 1)
    (hd : Stable d n) (h : n ≤ m) : series q t d n = series q t d m := by
  induction n generalizing d m with
  | zero =>
    have he : d = fun _ ↦ d 0 := funext fun j ↦ hd j (Nat.zero_le _)
    rw [he]
    exact (series_constant hq ht hu _ _).symm
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [series,series]
      exact congrArg (fun y ↦ 1 + t/(q:ℝ)^d 0 * y) (ih hd.shifted (Nat.le_of_succ_le_succ h))

theorem digits_mono (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) :
    Monotone (digits hq hw S) := by
  apply monotone_nat_of_le_succ
  intro i
  obtain ⟨A,hA,he⟩ := index_eq q w S (i+1)
  have h1 : height hq hw S (i+1) ≤ height hq hw S i + A.card := by
    apply (pow_strict hq).le_iff_le.mp
    change (q:ℝ)^height hq hw S (i+1) ≤ (q:ℝ)^(height hq hw S i + A.card)
    rw [pow_add,← index_eq_pow,← index_eq_pow,he,Nat.succ_mul,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (trial_le q w i hA) (by positivity)
  have h2 : height hq hw S (i+1) + A.card ≤ height hq hw S (i+1+1) := by
    apply (pow_strict hq).le_iff_le.mp
    change (q:ℝ)^(height hq hw S (i+1) + A.card) ≤ (q:ℝ)^height hq hw S (i+1+1)
    rw [pow_add,← index_eq_pow,← index_eq_pow,he,mul_assoc,← pow_add,← Nat.succ_mul]
    exact trial_le q w (i+1+1) hA
  unfold digits
  omega

/-- The exact local integral at t = q^(-s). Haar integration over the
second variable gives the prefactor, and over the first gives the
tail series. -/
def localMoment (hq : 2 ≤ q) (hw : Discrete q w) (S : Finset J) (t : ℝ) : ℝ :=
  (((q:ℝ)-1)/(q-t)) * ((1 - (1-t)*series q t (digits hq hw S) (cutoff hq hw S))/t)

theorem moment_iff_reading (hq : 2 ≤ q) (ht : 0 < t) (hu : t < 1)
    (hw : Discrete q w) (hv : Discrete q v) (S : Finset J) :
    localMoment hq hw S t = localMoment hq hv S t ↔ reading hq hw S = reading hq hv S := by
  have hp : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hne : ((q:ℝ)-1)/(q-t) ≠ 0 := div_ne_zero (by linarith) (by linarith)
  rw [localMoment,localMoment,mul_right_inj' hne,div_left_inj₀ ht.ne',sub_right_inj,
      mul_right_inj' (by linarith : 1-t ≠ 0),reading,reading,
      probability_iff hq (stable hq hw S) (stable hq hv S)]
  have hd := stable hq hw S
  have he := stable hq hv S
  refine ⟨series_injective hq ht hu (digits_mono hq hw S) (digits_mono hq hv S) hd he,?_⟩
  intro h
  rw [← h] at he ⊢
  rcases le_total (cutoff hq hw S) (cutoff hq hv S) with hl|hl
  · exact series_extend hq ht hu hd hl
  exact (series_extend hq ht hu he hl).symm

variable [DecidableEq J] {O I H : Type*} [CommRing O] [Fintype I] [Nonempty I]
    [Fintype H] [Nonempty H] {g : Gauge O ℝ}

/-- An arbitrary single positive real exponent suffices at all levels. -/
theorem moment_hierarchy (hq : 2 ≤ q) (ht : 0 < t) (hu : t < 1)
    (hg : IntegralGauge q g) (U : Matrix I J O) (V : Matrix H J O) (k : ℕ) :
    (∀ S : Finset J, S.card ≤ k →
      localMoment hq (discrete_weight hg U) S t = localMoment hq (discrete_weight hg V) S t) ↔
    (∀ S, S.Nonempty → S.card ≤ k →
      midpointValue (weight g U) S = midpointValue (weight g V) S) := by
  rw [← probability_hierarchy hq hg]
  exact forall_congr' fun S ↦ forall_congr' fun _ ↦
    moment_iff_reading hq ht hu (discrete_weight hg U) (discrete_weight hg V) S

end DegreeInvariants.RandomModulus
