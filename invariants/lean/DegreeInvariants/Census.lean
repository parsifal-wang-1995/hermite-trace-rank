module

public import DegreeInvariants.PencilReality

/-!
# Counting the solutions of the original two score equations

The count is by distinct ordered pairs (x,y) in ℂ², away from the
determinant. The real count requires x,y real. The positive count
additionally requires each of x + aᵢ y to be positive.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Filter Topology Polynomial Finset

open Classical in
def Census (n : ℕ) (a s : ℕ → ℝ) (R P : ℕ) : Prop :=
  (score n a s).roots.Nodup ∧
  ∃ f : Fin (2*n-3) → ℂ × ℂ, Function.Injective f ∧
    (∀ x y, Critical n a s x y ↔ ∃ i, f i = (x,y)) ∧
    (univ.filter fun i ↦ RealPoint (f i)).card = R ∧
    (univ.filter fun i ↦ PositivePoint n a (f i)).card = P

variable {n m r d : ℕ} {a s : ℕ → ℝ}

private theorem card_range_part {p : Fin d → Prop} [DecidablePred p] {l h : ℕ}
    (hd : h ≤ d) (hp : ∀ i : Fin d, p i ↔ l ≤ i.val ∧ i.val < h) :
    (univ.filter p).card = h-l := by
  rw [← Nat.card_Ico]
  refine card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
  · exact fun i hi ↦ mem_Ico.mpr ((hp i).mp (mem_filter.mp hi).2)
  · exact fun i _ j _ he ↦ Fin.ext he
  intro x hx
  obtain ⟨hl,hh⟩ := mem_Ico.mp hx
  exact ⟨⟨x,hh.trans_le hd⟩, mem_filter.mpr ⟨mem_univ _,(hp _).mpr ⟨hl,hh⟩⟩,rfl⟩

private theorem card_ends {p : Fin d → Prop} [DecidablePred p] {l h : ℕ}
    (hd : h ≤ d) (hl : l ≤ h) (hp : ∀ i : Fin d, p i ↔ i.val < l ∨ h ≤ i.val) :
    (univ.filter p).card = d-h+l := by
  have he : (univ.filter fun i ↦ ¬ p i).card = h-l :=
    card_range_part hd fun i ↦ by rw [hp i]; omega
  have ht := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ,Fintype.card_fin] at ht
  omega

theorem census_of_directions (hn : m+1 < n) (hr : r ≤ m)
    (ha : ∀ i, 0 < a i) (hs : ∀ i, 0 < s i) (hm : moment n a s ≠ 0)
    (z : Fin (2*n-3) → ℂ) (hz : Exhausts (score n a s) z)
    (hreg : ∀ i, Regular n a (z i))
    (hre : ∀ i, (z i).im = 0 ↔ i.val < 2*r ∨ 2*m ≤ i.val)
    (hsgn : ∀ i : Fin (2*n-3), (i.val < 2*r → Mixed n a (z i)) ∧
      (2*m ≤ i.val → 0 < (z i).re)) :
    Census n a s (2*n-3-2*m+2*r) (2*n-3-2*m) := by
  classical
  have hn' : 0 < n := by omega
  have he (i) : z i ∈ (score n a s).roots := (hz.2.2 _).mpr ⟨i,rfl⟩
  have hd (i) : funScore n a s (z i) = 0 := direction_of_root s (hreg i) (he i)
  have ht (i) := opt_ne hn' hs (hreg i) (hd i)
  let f := fun i ↦ point n a s (z i)
  have hdir (i) : (f i).1 / (f i).2 = z i :=
    mul_div_cancel_right₀ (z i) (ht i)
  have real (i) : RealPoint (f i) ↔ i.val < 2*r ∨ 2*m ≤ i.val :=
    (point_real_iff (ht i)).trans (hre i)
  have pos (i) : PositivePoint n a (f i) ↔ 2*m ≤ i.val := by
    constructor
    · intro h
      rcases (real i).mp h.1 with h'|h'
      · exact (not_positive_mixed s ((hsgn i).1 h') h).elim
      exact h'
    intro h
    exact point_positive hn' ha hs ((hre i).mpr (Or.inr h)) ((hsgn i).2 h)
  refine ⟨hz.2.1,f,?_,?_,card_ends (by omega) (by omega) real,
    card_range_part le_rfl (fun i ↦ (pos i).trans (by simp [i.isLt]))⟩
  · intro i j h
    apply hz.1
    rw [← hdir i,← hdir j,h]
  intro x y
  constructor
  · intro h
    have hy := no_infinity hn' hm h
    have h' := (critical_chart hn' a s (x/y) hy).mp (by rwa [div_mul_cancel₀ _ hy])
    obtain ⟨h₁,h₂,h₃⟩ := h'
    have hne : score n a s ≠ 0 := by
      have hroot := he ⟨0,by omega⟩
      intro hzero
      simp [hzero] at hroot
    have hroot : x/y ∈ (score n a s).roots := by
      rw [mem_roots hne, IsRoot.def, score_eval s h₁,h₃,mul_zero]
    obtain ⟨i,hi⟩ := (hz.2.2 _).mp hroot
    exact ⟨i,by simp only [f,point,hi,← h₂,div_mul_cancel₀ _ hy]⟩
  rintro ⟨i,hi⟩
  have hx : (f i).1 = x := congrArg Prod.fst hi
  have hy : (f i).2 = y := congrArg Prod.snd hi
  rw [← hx,← hy]
  exact (critical_chart hn' a s (z i) (ht i)).mpr ⟨hreg i,rfl,hd i⟩

/-- Eventual realization on the same pencil for any fixed m and r. -/
theorem census_eventually (hn : m+1 < n) (hr : r ≤ m) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      Census n (poles t) (sample m (coeff n m r) t) (2*n-3-2*m+2*r) (2*n-3-2*m) := by
  obtain ⟨x,z,hx,hz⟩ := pencil_branches hn hr
  have hreg := eventually_all.mpr fun i ↦
    regular_branch n (hx i).2.2.2 (hx i).1 (hx i).2.1
  have hs := eventually_all.mpr fun i ↦ all_signs hn hr (hx i).2.2.2 (hx i).2.2.1
  filter_upwards [positive_scale,hz,hreg,hs,moment_separates r hn] with t ht he hreg' hs' hmo
  apply census_of_directions hn hr _ _ hmo (fun i ↦ z i t) he.1 hreg' he.2 hs'
  · intro i
    unfold poles
    positivity
  intro i
  exact div_pos (coeff_pos _ _ (by omega) i) (by positivity)

end DegreeInvariants.Covariance
