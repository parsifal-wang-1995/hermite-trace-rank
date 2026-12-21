module

public import DegreeInvariants.MatrixGeometry

/-!
# The value on the actual expanded list of columns

At arbitrary prices on the expanded list, keep a least charge in
each group and lift one triangular presentation to those copies.
The lower estimate matches the upper restriction with equal prices.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Diagonal Restriction Three Finset

variable {O I J : Type} [CommRing O] [Fintype I] [Nonempty I] [Fintype J]
  [Nonempty J] [DecidableEq J] {g : Integral O} {V : Matrix I J O} {z : O}
  {m : J → ℕ} {y : J → ℝ} {Q : ℝ} {D : ℕ}

theorem selected_charge (p : Laws g z) (V : Matrix I J O)
    (s : ∀ j, Fin (m j)) {d : Copies m → ℝ} (hd : pos d) :
    cost g V (fun j ↦ d ⟨j,s j⟩) ≤ cost g (spread V m) d := by
  let v := fun j ↦ d ⟨j,s j⟩
  have h : ∀ j, 0 < v j := fun _ ↦ hd _
  obtain ⟨U,hU⟩ := eliminate g V h
  obtain ⟨j⟩ := ‹Nonempty J›
  have : Nonempty (Copies m) := ⟨⟨j,s j⟩⟩
  have he := support_bound p (flag_selected hU.toFlag s)
    (y := fun i ↦ (d i)⁻¹) (fun i ↦ inv_pos.mpr (hd i))
  simp only [quoteMass,inv_inv,Fintype.sum_sigma] at he
  change cost g V v ≤ _
  rw [← hU.total]
  refine le_trans (sum_le_sum fun i _ ↦ ?_) he
  rw [Fintype.sum_eq_single (s i)]
  · simp [chosen,v,div_eq_mul_inv]
  intro b hb
  simp [chosen,hb,g.zero]

theorem collapse (p : Laws g z) (V : Matrix I J O) (hm : ∀ j, 0 < m j)
    {d : Copies m → ℝ} (hd : d ∈ simplex univ) :
    ∃ v : J → ℝ, pos v ∧ (∑ j, (m j:ℝ)*v j) ≤ 1 ∧
      cost g V v ≤ cost g (spread V m) d := by
  choose s _ hs using fun j ↦ exists_min_image (univ : Finset (Fin (m j)))
    (fun b ↦ d ⟨j,b⟩) ⟨⟨0,hm j⟩,mem_univ _⟩
  refine ⟨fun j ↦ d ⟨j,s j⟩,fun _ ↦ hd.1 _ (mem_univ _),?_,
    selected_charge p V s (fun i ↦ hd.1 i (mem_univ _))⟩
  refine le_trans ?_ hd.2.le
  rw [Fintype.sum_sigma]
  refine sum_le_sum fun j _ ↦ ?_
  have he := sum_le_sum (s := univ) (hs j)
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using he

theorem Data.weighted_minimum (d : Data g V Q D (fun i ↦ (m i:ℝ)) y)
    {v : J → ℝ} (hv : pos v) (h : (∑ i, (m i:ℝ) * v i) ≤ 1) :
    (∑ i, (m i:ℝ)/y i)^2 ≤ cost g V v := by
  let B := ∑ i, (m i:ℝ)/y i
  have hb : 0 < B := sum_pos (fun i _ ↦ div_pos (d.counts i) (d.good i)) univ_nonempty
  let w := fun i ↦ B⁻¹ * (v i)⁻¹
  have hw : pos w := fun i ↦ mul_pos (inv_pos.mpr hb) (inv_pos.mpr (hv i))
  have best : problem (quoteMass g V) (fun i ↦ (m i:ℝ)) y ≤
      problem (quoteMass g V) (fun i ↦ (m i:ℝ)) w := by
    by_cases eq : w = y
    · rw [eq]
    exact (d.best w hw eq).le
  have e : quoteMass g V w = B⁻¹ * cost g V v := by
    unfold w
    rw [scaled_mass _ _ _ (inv_pos.mpr hb)]
    simp only [quoteMass,inv_inv]
  have charge : (∑ i, (m i:ℝ) / w i) ≤ B := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h hb.le).trans_eq (mul_one _))
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    unfold w
    rw [div_eq_mul_inv,mul_inv,inv_inv,inv_inv,mul_left_comm]
  unfold problem at best
  rw [d.balance,e] at best
  have he : B+B ≤ B⁻¹ * cost g V v+B := best.trans (add_le_add le_rfl charge)
  have hu := le_of_add_le_add_right he
  rw [le_inv_mul_iff₀ hb,← sq] at hu
  exact hu

theorem repeated_actual (d : Data g V Q D (fun i ↦ (m i:ℝ)) y) (p : Laws g z)
    (hm : ∀ i, 0 < m i) :
    Real.sqrt (p.val (copy (spread V m))) = ∑ i, (m i:ℝ) / y i := by
  obtain ⟨i⟩ := ‹Nonempty J›
  have : Nonempty (Copies m) := ⟨⟨i,⟨0,hm i⟩⟩⟩
  have up := spread_upper p V m hm d.good
  rw [d.balance,demand,← sq] at up
  have low : (∑ i, (m i:ℝ)/y i)^2 ≤ p.val (copy (spread V m)) := by
    apply (p.price_rule _).2
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨w,hw,hc,hp⟩ := collapse p V hm hv
    exact (d.weighted_minimum hw hc).trans hp
  rw [le_antisymm up low,Real.sqrt_sq (sum_nonneg
    fun j _ ↦ (div_pos (d.counts j) (d.good j)).le)]

end DegreeInvariants.Grid
