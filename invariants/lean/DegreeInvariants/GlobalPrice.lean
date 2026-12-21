module

public import DegreeInvariants.DualOptimum
public import DegreeInvariants.OddPrices

/-!
# A box containing the entire first sublevel set

Each nonzero column supplies a lower bound growing linearly with
its price. The reciprocal term supplies the opposite bound.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I]
  [Fintype J] [Nonempty J] [DecidableEq J] {g : Integral O} {z : O}
  {V : Matrix I J O} {A : J → ℝ}

theorem global_price (p : Laws g z) (hn : ∀ j, ∃ i, V i j ≠ 0) (ha : pos A) :
    ∃ u, pos u ∧ ∀ v, pos v → v ≠ u →
      problem (quoteMass g V) A u < problem (quoteMass g V) A v := by
  choose f hf using hn
  let Q := (2:ℝ)
  let M := quoteMass g V
  let o : J → ℝ := fun _ ↦ 1
  let B := problem M A o
  let bound (j : J) := max (B / g.val (V (f j) j)) (B / A j)
  obtain ⟨i,_,maximal⟩ := exists_max_image univ bound univ_nonempty
  obtain ⟨n,hb⟩ := pow_unbounded_of_one_lt (bound i) (show 1 < Q by norm_num [Q])
  let K : ℤ := n
  have wall (j : J) : bound j < Q^K := by
    rw [show K = (n:ℤ) from rfl,zpow_natCast]
    exact (maximal j (mem_univ _)).trans_lt hb
  have hq : 1 < Q := by norm_num [Q]
  have hk : 0 ≤ K := Int.natCast_nonneg _
  obtain ⟨u,hu,best,_⟩ := optimal_box (envelope p V) hq hk ha
  have good : pos u := box_pos (zero_lt_one.trans hq) hu
  have sublevel (v : J → ℝ) (hv : pos v) (le : problem M A v ≤ B) (j) :
      Q^(-K) ≤ v j ∧ v j ≤ Q^K := by
    have a : A j / v j ≤ ∑ x, A x / v x :=
      single_le_sum (f := fun x ↦ A x / v x)
        (fun x _ ↦ (div_pos (ha x) (hv x)).le) (mem_univ j)
    have b : M v ≤ B := (le_add_of_nonneg_right ((div_pos (ha j) (hv j)).le.trans a)).trans le
    have c := a.trans ((le_add_of_nonneg_left (quote_nonneg g V hv)).trans le)
    have e := dominates V g (fun i ↦ inv_pos.mpr (hv i)) (f j) j
    rw [div_inv_eq_mul,mul_comm] at e
    obtain ⟨w1,w2⟩ := max_lt_iff.mp (wall j)
    constructor
    · rw [zpow_neg]
      apply le_of_lt
      rw [inv_lt_comm₀ (zpow_pos (zero_lt_one.trans hq) _) (hv j)]
      refine lt_of_le_of_lt ?_ w2
      rw [le_div_iff₀ (ha j),mul_comm,← div_eq_mul_inv]
      exact c
    exact ((le_div_iff₀ (g.pos (hf j))).mpr (e.trans b)).trans w1.le
  refine ⟨u,good,?_⟩
  intro v hv ne
  rcases le_or_gt (problem M A v) B with le|gt
  · exact best v (sublevel v hv le) ne
  by_cases h : o = u
  · rw [← h]; exact gt
  exact (best o (sublevel o (fun _ ↦ one_pos) le_rfl) h).trans gt

end DegreeInvariants.Grid
