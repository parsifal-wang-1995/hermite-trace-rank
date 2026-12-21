module

public import DegreeInvariants.PrincipalPrice
public import DegreeInvariants.PrimeDensities

/-!
# From a rank table to one exact three-site value

The two-level lifting U over tI changes an ordinary rank r to
q times cardinality plus (1-q) times r. This transformation commutes
with the principal construction. We work with the integer rank table
so the proof covers every matroid, including those with loops.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Principal
open Finset Density Prices

variable {J : Type*}

def liftRank (q : ℝ) (r : Finset J → ℝ) (A : Finset J) : ℝ :=
  q * (A.card : ℝ) + (1-q) * r A

def liftPoint (q : ℝ) (x : J → ℝ) (i : J) : ℝ := q + (1-q) * x i

variable {r : Finset J → ℝ} {S : Finset J} {x : J → ℝ} {q : ℝ}

theorem sum_lift (q : ℝ) (x : J → ℝ) (A : Finset J) :
    ∑ i ∈ A, liftPoint q x i = q * (A.card : ℝ) + (1-q) * ∑ i ∈ A, x i := by
  simp only [liftPoint, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [mul_comm q]

theorem Base.lift (hx : Base r S x) (hq : q < 1) :
    Base (liftRank q r) S (liftPoint q x) := by
  have hq' : 0 < 1-q := sub_pos.mpr hq
  constructor
  · intro T ht
    rw [sum_lift]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hx.feasible T ht) hq'.le)
  · intro c
    have he : low S (liftPoint q x) c = low S x ((c-q)/(1-q)) := by
      ext i
      simp only [low, mem_filter, liftPoint, le_div_iff₀ hq', le_sub_iff_add_le,
        mul_comm (x i), add_comm q]
    rw [he,sum_lift, hx.tight]
    rfl

variable {R : Finset J → ℕ}

def realRank (R : Finset J → ℕ) (T : Finset J) : ℝ := (R T : ℝ)

theorem Base.nonneg (hx : Base (realRank R) S x) (i : J) (hi : i ∈ S) : 0 ≤ x i :=
  hx.lower (fun T _ => by simp [realRank]) i hi

theorem Base.bounded (hx : Base (realRank R) S x) (hb : ∀ i ∈ S, R {i} ≤ 1)
    (i : J) (hi : i ∈ S) : x i ≤ 1 := by
  refine (hx.upper i hi).trans ?_
  unfold realRank
  exact_mod_cast hb i hi

theorem Base.lift_positive (hx : Base (realRank R) S x)
    (hq : 0 < q) (hq' : q < 1) (i : J) (hi : i ∈ S) : 0 < liftPoint q x i :=
  add_pos_of_pos_of_nonneg hq (mul_nonneg (sub_nonneg.mpr hq'.le) (hx.nonneg i hi))

/-- Each distinct real coordinate is the rank jump divided by the size
of its layer. This extracts a rational number in [0,1]. -/
theorem Base.rational_bounded (hx : Base (realRank R) S x) (hb : ∀ i ∈ S, R {i} ≤ 1)
    (i : J) (hi : i ∈ S) : ∃ b : Slope, (b.val : ℝ) = x i ∧ Bounded S.card b := by
  classical
  let T := low S x (x i)
  let A := S.filter fun j => x j < x i
  let B := T \ A
  have hA : A ⊆ T := fun j hj => mem_filter.mpr
    ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.le⟩
  have hn : B.Nonempty := ⟨i, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi,le_rfl⟩, by simp [A]⟩⟩
  have he : (∑ j ∈ B, x j) = (B.card : ℝ) * x i := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl ?_
    intro j hj
    obtain ⟨ht,ha⟩ := mem_sdiff.mp hj
    obtain ⟨hj',hle⟩ := mem_filter.mp ht
    exact le_antisymm hle (le_of_not_gt fun h => ha (mem_filter.mpr ⟨hj',h⟩))
  let z := ((R T : ℚ) - R A) / B.card
  have hc : (0 : ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hq : (z : ℝ) = x i := by
    dsimp [z]
    push_cast
    rw [div_eq_iff hc.ne',mul_comm]
    have ha : ∑ j ∈ A, x j = (R A : ℝ) := (hx.restrict_lt (x i)).full
    have ht : ∑ j ∈ T, x j = (R T : ℝ) := hx.tight (x i)
    rw [← ht,← ha,← sum_sdiff_eq_sub hA]
    exact he
  have h₀ : 0 ≤ z := by
    exact_mod_cast (show (0:ℝ) ≤ z by rw [hq]; exact hx.nonneg i hi)
  have h₁ : z ≤ 1 := by
    exact_mod_cast (show (z:ℝ) ≤ 1 by rw [hq]; exact hx.bounded hb i hi)
  have hc' : (0 : ℚ) < B.card := Nat.cast_pos.mpr (card_pos.mpr hn)
  have hle : R A ≤ R T := by
    have l := (le_div_iff₀ hc').mp h₀
    rw [zero_mul] at l
    exact_mod_cast sub_nonneg.mp l
  have hsize : R T - R A ≤ B.card := by
    have l := (div_le_iff₀ hc').mp h₁
    rw [one_mul,← Nat.cast_sub hle] at l
    exact_mod_cast l
  have hv : B.card ≤ S.card := card_le_card (sdiff_subset.trans (filter_subset _ _))
  have hpos := card_pos.mpr hn
  refine ⟨⟨z,h₀,h₁⟩,hq,R T - R A,B.card - (R T - R A),by omega,by omega,?_⟩
  change z = _ / _
  rw [Nat.add_sub_of_le hsize, Nat.cast_sub hle]

theorem Base.rational (hx : Base (realRank R) S x) (hb : ∀ i ∈ S, R {i} ≤ 1)
    (i : J) (hi : i ∈ S) : ∃ b : Slope, (b.val : ℝ) = x i := by
  obtain ⟨b,he,_⟩ := hx.rational_bounded hb i hi
  exact ⟨b,he⟩

theorem Base.code (hx : Base (realRank R) S x) (hb : ∀ i ∈ S, R {i} ≤ 1) :
    ∃ b : J → Slope, ∀ i ∈ S, ((b i).val : ℝ) = x i := by
  classical
  have ex (i : J) : ∃ b : Slope, i ∈ S → (b.val : ℝ) = x i := by
    by_cases hi : i ∈ S
    · obtain ⟨b, he⟩ := hx.rational hb i hi
      exact ⟨b,fun _ => he⟩
    · exact ⟨⟨0,le_rfl,zero_le_one⟩,fun h => (hi h).elim⟩
  exact Classical.axiomOfChoice ex

theorem Base.reading_eq (hx : Base (realRank R) S x) (hq : 0 < q) (hq' : q < 1)
    (b : J → Slope) (hb : ∀ i ∈ S, ((b i).val : ℝ) = x i)
    {z : ℝ} (hz : IsGLB (trials (liftRank q (realRank R)) S) z) :
    z = reading q (S.val.map b) := by
  rw [hz.unique ((hx.lift hq').midpoint (hx.lift_positive hq hq')).isGLB,
    reading,Multiset.map_map]
  change (∑ i ∈ S, Real.sqrt (liftPoint q x i)) = ∑ i ∈ S, (part q ∘ b) i
  apply sum_congr rfl
  intro i hi
  simp only [Function.comp_apply,part,liftPoint,hb i hi]
  congr 1
  ring

/-- Fixed placement and scale recover the principal coordinates, as an
unlabelled multiset, from the two priced midpoint problems. -/
theorem slope_recovery {J' : Type*} {R' : Finset J' → ℕ} {S' : Finset J'}
    {y : J' → ℝ} {u v : ℝ} (hx : Base (realRank R) S x)
    (hy : Base (realRank R') S' y) (hb : ∀ i ∈ S, R {i} ≤ 1)
    (hb' : ∀ i ∈ S', R' {i} ≤ 1)
    (hu : IsGLB (trials (liftRank (Real.exp (-2)) (realRank R)) S) u)
    (hv : IsGLB (trials (liftRank (Real.exp (-2)) (realRank R')) S') v)
    (eq : u = v) : S.val.map x = S'.val.map y := by
  obtain ⟨b,hb⟩ := hx.code hb
  obtain ⟨c,hc⟩ := hy.code hb'
  have hq := Real.exp_pos (-2)
  have hq' : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have same := scale_one ((hx.reading_eq hq hq' b hb hu).symm.trans
    (eq.trans (hy.reading_eq hq hq' c hc hv)))
  have e := congrArg (Multiset.map (fun t : Slope => (t.val : ℝ))) same
  rw [Multiset.map_map,Multiset.map_map] at e
  exact (Multiset.map_congr rfl (fun i hi => (hb i hi).symm)).trans
    (e.trans (Multiset.map_congr rfl hc))

theorem Base.code_bounded (hx : Base (realRank R) S x) (hb : ∀ i ∈ S, R {i} ≤ 1)
    (b : J → Slope) (he : ∀ i ∈ S, ((b i).val : ℝ) = x i)
    {n : ℕ} (hn : S.card ≤ n) : ∀ d ∈ S.val.map b, Bounded n d := by
  intro d hd
  obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hd
  obtain ⟨e,h,hbd⟩ := hx.rational_bounded hb i hi
  have heq : b i = e := Subtype.ext (Rat.cast_injective ((he i hi).trans h.symm))
  rw [heq]
  obtain ⟨u,v,hu,hv,huv⟩ := hbd
  exact ⟨u,v,hu,hv.trans hn,huv⟩

/-- Choose the prime before either rank table. The two ground sets
may have different sizes and may have loops. -/
theorem uniform_prime (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2^18*n^8 ∧
    ∀ (J J' : Type) (S : Finset J) (T : Finset J') (R : Finset J → ℕ) (R' : Finset J' → ℕ)
      (x : J → ℝ) (y : J' → ℝ) (z : ℝ),
    S.card ≤ n → T.card ≤ n → Base (realRank R) S x → Base (realRank R') T y →
    (∀ i ∈ S, R {i} ≤ 1) → (∀ i ∈ T, R' {i} ≤ 1) →
    IsGLB (trials (liftRank (primeBase p) (realRank R)) S) z →
    IsGLB (trials (liftRank (primeBase p) (realRank R')) T) z →
    S.val.map x = T.val.map y := by
  obtain ⟨p,hp,hbig,hb,separate⟩ := polynomial_prime_recovery hn
  refine ⟨p,hp,hbig,hb,?_⟩
  intro J J' S T R R' x y z hs ht hx hy hl hl' hu hv
  obtain ⟨b,he⟩ := hx.code hl
  obtain ⟨c,hf⟩ := hy.code hl'
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hq : 0 < primeBase p := by unfold primeBase; positivity
  have hq' : primeBase p < 1 := by
    unfold primeBase
    exact (div_lt_one (by positivity)).mpr (by nlinarith)
  have same := separate (S.val.map b) (T.val.map c) (by simpa using hs) (by simpa using ht)
    (hx.code_bounded hl b he hs) (hy.code_bounded hl' c hf ht)
    ((hx.reading_eq hq hq' b he hu).symm.trans (hy.reading_eq hq hq' c hf hv))
  have e := congrArg (Multiset.map (fun t : Slope => (t.val : ℝ))) same
  rw [Multiset.map_map,Multiset.map_map] at e
  exact (Multiset.map_congr rfl (fun i hi => (he i hi).symm)).trans
    (e.trans (Multiset.map_congr rfl hf))

end DegreeInvariants.Principal
