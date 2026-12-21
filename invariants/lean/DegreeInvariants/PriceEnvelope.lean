module

public import DegreeInvariants.SpreadBounds
public import DegreeInvariants.GridTies

/-!
# Supporting vectors and the compact dual problem

All inequalities defining the feasible set are closed linear
inequalities in c. One weighted elimination supplies an element
attaining the score at any positive price vector.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Finset

variable {J : Type} [Fintype J] {M : (J → ℝ) → ℝ}

def value (c y : J → ℝ) := ∑ i, c i * y i

def dual (M : (J → ℝ) → ℝ) : Set (J → ℝ) :=
  {c | (∀ i, c i ∈ Set.Icc (0:ℝ) 1) ∧ (∀ y, pos y → value c y ≤ M y)}

def Envelope (M : (J → ℝ) → ℝ) : Prop :=
  ∀ y, pos y → ∃ c ∈ dual M, value c y = M y

theorem envelope {O I : Type} [CommRing O] [Fintype I] [Nonempty I]
    [Nonempty J] [DecidableEq J] {g : Integral O} {z : O}
    (p : Laws g z) (V : Matrix I J O) : Envelope (quoteMass g V) := by
  intro y hy
  obtain ⟨U,h⟩ := eliminate g V (fun i ↦ inv_pos.mpr (hy i))
  refine ⟨fun i ↦ g.val (U i i),⟨fun i ↦ ⟨g.nonneg _,g.le_one _⟩,
    fun _ h' ↦ support_bound p h.toFlag h'⟩,?_⟩
  simpa only [value,quoteMass,div_inv_eq_mul] using h.total

theorem compact_dual (M : (J → ℝ) → ℝ) : IsCompact (dual M) := by
  have closed : IsClosed {c | ∀ y, pos y → value c y ≤ M y} := by
    have eq : {c | ∀ y, pos y → value c y ≤ M y} =
        ⋂ y, ⋂ (_ : pos y), {c | value c y ≤ M y} := by ext; simp
    rw [eq]
    exact isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_le (continuous_finsetSum _ fun i _ ↦
        (continuous_apply i).mul continuous_const) continuous_const
  exact (isCompact_pi_infinite (s := fun _ : J ↦ Set.Icc (0:ℝ) 1)
    (fun _ ↦ isCompact_Icc)).inter_right closed

theorem along_left (x y z : J → ℝ) (t : ℝ) :
    value (along x y t) z = (1-t)*value x z + t*value y z := by
  unfold value
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold along
  ring

theorem along_right (x y z : J → ℝ) (t : ℝ) :
    value z (along x y t) = (1-t)*value z x + t*value z y := by
  unfold value
  rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold along
  ring

theorem along_dual {x y : J → ℝ} (hx : x ∈ dual M) (hy : y ∈ dual M)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) : along x y t ∈ dual M := by
  constructor
  · intro i
    obtain ⟨lo,hi⟩ := along_between (x := x) (y := y) ht ht' i
    exact ⟨(le_min (hx.1 i).1 (hy.1 i).1).trans lo,hi.trans (max_le (hx.1 i).2 (hy.1 i).2)⟩
  intro z hz
  rw [along_left]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) (sub_nonneg.mpr ht'.le))
    (mul_le_mul_of_nonneg_left (hy.2 z hz) ht.le)).trans_eq (by ring)

theorem Envelope.convex (env : Envelope M) {x y : J → ℝ} (hx : pos x) (hy : pos y)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    M (along x y t) ≤ (1-t)*M x + t*M y := by
  obtain ⟨c,hc,e⟩ := env _ (along_pos hx hy ht ht')
  rw [← e,along_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (hc.2 _ hx) (sub_nonneg.mpr ht'.le))
    (mul_le_mul_of_nonneg_left (hc.2 _ hy) ht.le)

theorem Envelope.add {x y : J → ℝ} (env : Envelope M) (hx : pos x) (hy : pos y) :
    M (x+y) ≤ M x + M y := by
  obtain ⟨c,hc,e⟩ := env (x+y) (fun i ↦ add_pos (hx i) (hy i))
  have eq : value c (x+y) = value c x + value c y := by
    simp only [value,Pi.add_apply,mul_add,sum_add_distrib]
  rw [← e,eq]
  exact add_le_add (hc.2 _ hx) (hc.2 _ hy)

end DegreeInvariants.Grid
