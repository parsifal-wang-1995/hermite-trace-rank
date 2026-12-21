module

public import DegreeInvariants.PencilSamples

/-!
# Indexing the d = 2n−3 roots

The first 2m labels come in pairs with one scale per pair. Subsequent
labels use successive scales. The first 2r roots in the cluster have
real initial terms, all to the left of -1 at their own scale.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Covariance
open Filter Topology

def tier (m i : ℕ) : ℕ := if i < 2*m then 2*(i/2+1) else i+1

def Mark (m r i : ℕ) (x : ℂ) : Prop :=
  (x.im = 0 ↔ i < 2*r ∨ 2*m ≤ i) ∧
    (i < 2*r → x.re < -1) ∧ (2*m ≤ i → 0 < x.re)

variable {n m r : ℕ}

theorem single_lead (r : ℕ) (i : ℕ) (hm : 2*m ≤ i) (hn : i < 2*n-3) :
    ∃ x, Leading n m r (i+1) x ∧ 0 < x.re ∧ x.im = 0 := by
  by_cases h : i % 2 = 0
  · rw [show i + 1 = 2*(i/2)+1 by omega]
    exact at_gap _ (by omega) (by omega)
  rw [show i + 1 = 2*(i/2+1) by omega]
  exact at_outer _ (by omega) (by omega)

theorem face_list (hn : m+1 < n) (hr : r ≤ m) :
    ∃ a : Fin (2*n-3) → ℂ,
      (∀ i : Fin (2*n-3), Leading n m r (tier m i) (a i) ∧ Mark m r i (a i)) ∧
      ∀ i j : Fin (2*n-3), i ≠ j → tier m i ≠ tier m j ∨ a i ≠ a j := by
  classical
  have h₁ (j : ℕ) : ∃ x y : ℂ, 1 ≤ j → j ≤ m →
      x ≠ y ∧ kind (j ≤ r) x ∧ kind (j ≤ r) y ∧
        Leading n m r (2*j) x ∧ Leading n m r (2*j) y := by
    by_cases h : 1 ≤ j ∧ j ≤ m
    · obtain ⟨x,y,hxy⟩ := two_inner r h.1 h.2 hn
      exact ⟨x,y,fun _ _ ↦ hxy⟩
    exact ⟨0,0,fun h₁ h₂ ↦ (h ⟨h₁,h₂⟩).elim⟩
  have h₂ (i : Fin (2*n-3)) : ∃ x : ℂ, 2*m ≤ i.val →
      Leading n m r (i.val+1) x ∧ 0 < x.re ∧ x.im = 0 := by
    by_cases h : 2*m ≤ i.val
    · obtain ⟨x,hx⟩ := single_lead r _ h i.isLt
      exact ⟨x,fun _ ↦ hx⟩
    exact ⟨0,fun he ↦ (h he).elim⟩
  choose x y p using h₁
  choose z q using h₂
  let a := fun i : Fin (2*n-3) ↦ if i.val < 2*m then
    if i.val%2 = 0 then x (i.val/2+1) else y (i.val/2+1)
    else z i
  refine ⟨a,?_,?_⟩
  · intro i
    by_cases h : i.val < 2*m
    · obtain ⟨_,hx,hy,hl,hl'⟩ := p (i.val/2+1) (by omega) (by omega)
      have aux (w : ℂ) (hw : kind (i.val/2+1 ≤ r) w) : Mark m r i w :=
        ⟨hw.2.2.1.trans (by omega),fun hr' ↦ hw.2.2.2 (by omega),fun he ↦ (by omega)⟩
      simp only [tier, a, ite_eq_left h]
      split
      · exact ⟨hl,aux _ hx⟩
      exact ⟨hl',aux _ hy⟩
    obtain ⟨hl,hz,hi⟩ := q i (by omega)
    simp only [tier,a,ite_eq_right h]
    exact ⟨hl,⟨by simp [hi,show 2*m ≤ i.val by omega],fun he ↦ (by omega), fun _ ↦ hz⟩⟩
  intro i j h
  by_cases e : tier m i = tier m j
  · right
    have hne : i.val ≠ j.val := mt Fin.ext h
    unfold tier at e
    split_ifs at e with hi hj <;> try omega
    have he : j.val/2+1 = i.val/2+1 := by omega
    have hxy := (p (i.val/2+1) (by omega) (by omega)).1
    simp only [a,ite_eq_left hi,ite_eq_left hj,he]
    split_ifs <;> first | solve | omega | exact Ne.symm hxy
  exact Or.inl e

/-- All roots of the actual score polynomial, including the reality
classification. No assumption of simple roots enters. -/
theorem pencil_branches (hn : m+1 < n) (hr : r ≤ m) :
    ∃ (a : Fin (2*n-3) → ℂ) (z : Fin (2*n-3) → ℝ → ℂ),
      (∀ i, a i ≠ 0 ∧ a i+1 ≠ 0 ∧ Mark m r i (a i) ∧ Scaled (tier m i) (a i) (z i)) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        Exhausts (pencil n m (coeff n m r) t) (fun i ↦ z i t) ∧
        ∀ i, (z i t).im = 0 ↔ i.val < 2*r ∨ 2*m ≤ i.val := by
  obtain ⟨a,h,hs⟩ := face_list hn hr
  have he (i : Fin (2*n-3)) : ∃ z : ℝ → ℂ, Scaled (tier m i) (a i) z ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), z t ∈ (pencil n m (coeff n m r) t).roots := by
    obtain ⟨⟨h₀,h₁,h₂,h₃⟩,_⟩ := h i
    exact lift_initial h₀ h₁ h₂ (by norm_num) (by norm_num) h₃
  choose z hz using he
  refine ⟨a,z,fun i ↦ ⟨(h i).1.1,(h i).1.2.1,(h i).2,(hz i).1⟩,?_⟩
  have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), (pencil n m (coeff n m r) t).natDegree ≤
    Fintype.card (Fin (2*n-3)) := Eventually.of_forall fun t ↦
      (score_degree _ _ _).trans_eq (Fintype.card_fin _).symm
  filter_upwards [scaled_complete hd (Eventually.of_forall fun t ↦ roots_conj _ _ _)
    (fun i ↦ (h i).1.1) hs z (fun i ↦ (hz i).1) (fun i ↦ (hz i).2)] with t ht
  exact ⟨ht.1,fun i ↦ (ht.2 i).trans (h i).2.1⟩

end DegreeInvariants.Covariance
