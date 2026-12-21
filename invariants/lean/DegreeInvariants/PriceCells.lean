module

public import DegreeInvariants.PriceElimination
public import DegreeInvariants.PriceGrid

/-!
# The comparison regions of weighted elimination

A legal sequence of integral pivot operations stays legal when
all the comparisons between shifted prices are preserved. Its
linear cost extends a short distance backwards as well. Therefore
every supporting vector at the starting point also supports the
cost at the endpoint, even in the presence of ties.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Filter Topology Finset

variable {J : Type}

def agrees (Q : ℝ) (x y : J → ℝ) :=
  ∀ i j (a b : ℤ), Q^a * x i ≤ Q^b * x j → Q^a * y i ≤ Q^b * y j

def back (x y : J → ℝ) (t : ℝ) (i : J) := x i + t * (x i - y i)

theorem back_positive [Fintype J] {x : J → ℝ} (hx : pos x) (y : J → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), pos (back x y t) := by
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun t ↦ back x y t i) :=
    continuous_const.add (continuous_id.mul continuous_const)
  exact (hc.tendsto 0).eventually (lt_mem_nhds (by simpa [back] using hx i))

theorem back_le {x y : J → ℝ} {c d : ℝ} {i j : J}
    (h : c*x i ≤ d*x j) (tie : c*x i = d*x j → c*y i = d*y j) :
    ∀ᶠ t in 𝓝 (0:ℝ), c*back x y t i ≤ d*back x y t j := by
  rcases h.eq_or_lt with e|lt
  · apply Eventually.of_forall
    intro t
    unfold back
    nlinarith only [e,congrArg (t * ·) e,congrArg (t * ·) (tie e)]
  have hc (a : ℝ) (k : J) : Continuous (fun t ↦ a*back x y t k) :=
    continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const))
  have he := (hc c i).continuousAt.eventually_lt (hc d j).continuousAt
    (x₀ := (0:ℝ)) (by simpa [back] using lt)
  exact he.mono fun _ hl ↦ hl.le

variable {O I : Type} [CommRing O] {Q : ℝ} {g : Integral O}

def discrete (g : Integral O) (Q : ℝ) : Prop :=
  ∀ z, z ≠ 0 → ∃ k : ℤ, g.val z = Q^k

theorem agrees.transport {x y : J → ℝ} (a : agrees Q x y) (hg : discrete g Q)
    (hy : pos y) {p q : O} {i j : J} (hn : 0 < g.val q)
    (h : g.val p * x i ≤ g.val q * x j) : g.val p * y i ≤ g.val q * y j := by
  by_cases hp : p = 0
  · rw [hp,g.zero,zero_mul]
    exact (mul_pos hn (hy j)).le
  obtain ⟨l,hl⟩ := hg p hp
  obtain ⟨r,hr⟩ := hg q (fun hq ↦ hn.ne' ((congrArg _ hq).trans g.zero))
  rw [hl,hr] at h ⊢
  exact a _ _ _ _ h

variable [Fintype I] [Nonempty I] [Fintype J] [DecidableEq J]

def quoteMass (g : Integral O) (V : Matrix I J O) (x : J → ℝ) :=
  cost g V (fun j ↦ (x j)⁻¹)

theorem linear_segment (hg : discrete g Q) (V : Matrix I J O) {x y : J → ℝ}
    (hx : pos x) (hy : pos y) (a : agrees Q x y) :
    ∀ᶠ t in 𝓝 (0:ℝ), quoteMass g V (back x y t) =
      quoteMass g V x + t * (quoteMass g V x - quoteMass g V y) := by
  classical
  suffices ∀ (s : Finset J) (W : Matrix I J O), active W = s →
      ∀ᶠ t in 𝓝 (0:ℝ), quoteMass g W (back x y t) =
        quoteMass g W x + t * (quoteMass g W x - quoteMass g W y) from this _ V rfl
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro W hs
    by_cases zero : ∀ i j, W i j = 0
    · simp [quoteMass,cost_zero _ _ zero]
    obtain ⟨T,i,j,c,r,p,lt⟩ := choose_step g W (fun j ↦ inv_pos.mpr (hx j)) zero
    rw [hs] at lt
    have hp : 0 < g.val (W i j) := p.pivot.trans_gt (mul_pos p.pos (inv_pos.mpr (hx j)))
    let best (z : J → ℝ) :=
      ∀ b l, g.val (W b l) * z l ≤ g.val (W i j) * z j
    have bx : best x := by
      intro b l
      have e := p.bound b l
      rw [p.pivot,mul_assoc,inv_mul_cancel₀ (hx j).ne',mul_one]
      exact (le_div_iff₀ (hx l)).mp (by simpa only [div_eq_mul_inv] using e)
    have by' : best y := fun b l ↦ a.transport hg hy hp (bx b l)
    have bt : ∀ᶠ t in 𝓝 (0:ℝ), best (back x y t) := by
      apply eventually_all.mpr
      intro b
      apply eventually_all.mpr
      intro l
      refine back_le (bx b l) ?_
      intro e
      have hp' : 0 < g.val (W b l) :=
        pos_of_mul_pos_left (e.trans_gt (mul_pos hp (hx j))) (hx l).le
      exact le_antisymm (by' b l) (a.transport hg hy hp' e.symm.le)
    have evalAt (z) (hz : pos z) (hb : best z) :
        quoteMass g W z = g.val (W i j) * z j + quoteMass g T z := by
      have st : Step g W T (fun l ↦ (z l)⁻¹) i j c (g.val (W i j)*z j) := by
        refine ⟨(fun l ↦ inv_pos.mpr (hz l)),mul_pos hp (hz j),?_,?_,p.rem,p.clear⟩
        · rw [mul_assoc,mul_inv_cancel₀ (hz j).ne',mul_one]
        intro b l
        rw [← div_eq_mul_inv]
        exact (le_div_iff₀ (hz l)).mpr (hb b l)
      exact st.cost_eq
    filter_upwards [ih _ lt T rfl,bt,back_positive hx y] with t ht hb hz
    rw [evalAt _ hz hb,evalAt x hx bx,evalAt y hy by',ht,back]
    ring

theorem exact_on_cell (hg : discrete g Q) (V : Matrix I J O) {x y : J → ℝ}
    (hx : pos x) (hy : pos y) (a : agrees Q x y) (c : J → ℝ)
    (h : ∀ z, pos z → (∑ i, c i * z i) ≤ quoteMass g V z)
    (he : (∑ i, c i * x i) = quoteMass g V x) :
    (∑ i, c i * y i) = quoteMass g V y := by
  have ea : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht',hp⟩ := (ea.and (((linear_segment hg V hx hy a).and
    (back_positive hx y)).filter_mono nhdsWithin_le_nhds)).exists
  have bound := h _ hp
  have identity : (∑ i, c i * back x y t i) =
      (∑ i, c i * x i) + t*((∑ i, c i*x i) - ∑ i, c i*y i) := by
    rw [← sum_sub_distrib,Finset.mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold back
    ring
  rw [identity,he,ht'] at bound
  refine le_antisymm (h _ hy) ?_
  linarith only [(mul_le_mul_iff_right₀ ht).mp (le_of_add_le_add_left bound)]

end DegreeInvariants.Grid
