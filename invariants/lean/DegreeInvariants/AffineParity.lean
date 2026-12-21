module

public import DegreeInvariants.AffineConjugation

/-!
# The odd complex count near a real model point

For all sufficiently close samples, any finite set enumerating the
entire complex score fiber has odd cardinality. The proof pairs all
but the single real solution by complex conjugation.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Affine
open Matrix Filter Finset
open scoped Matrix.Norms.Frobenius Topology

theorem paired_even {α : Type} (f : α → α) (hf : Function.Involutive f)
    (A : Finset α) (ha : ∀ a ∈ A, f a ∈ A ∧ f a ≠ a) : A.card % 2 = 0 := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have hy := (ha x hx).2
    have he := mem_erase.mpr ⟨hy,(ha x hx).1⟩
    let B := (A.erase x).erase (f x)
    have hb : B ⊂ A := (erase_ssubset he).trans (erase_ssubset hx)
    have h : B.card % 2 = 0 := by
      apply ih B hb
      intro a ha'
      obtain ⟨h₁,ha'⟩ := mem_erase.mp ha'
      obtain ⟨h₂,ha'⟩ := mem_erase.mp ha'
      refine ⟨mem_erase.mpr ⟨hf.injective.ne h₂,mem_erase.mpr ⟨?_,(ha a ha').1⟩⟩,
        (ha a ha').2⟩
      intro hap
      exact h₁ ((hf a).symm.trans (congrArg f hap))
    have h₁ : B.card + 1 = (A.erase x).card := card_erase_add_one he
    have h₂ := card_erase_add_one hx
    omega

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Submodule ℝ (Mat ι)} {S : Mat ι}

def Count (L : Submodule ℝ (Mat ι)) (S : Mat ι) (d : ℕ) : Prop :=
  ∃ A : Finset (ComplexMat ι), A.card = d ∧ ∀ Z, Z ∈ A ↔ ComplexScore L S Z

theorem count_odd {d : ℕ} (h : ∃! X, Score L S X) (hd : Count L S d) : Odd d := by
  classical
  obtain ⟨X,hX,hu⟩ := h
  obtain ⟨A,rfl,ha⟩ := hd
  have hx : lift X ∈ A := (ha _).mpr (score_lift_iff.mpr hX)
  have even : (A.erase (lift X)).card % 2 = 0 := by
    apply paired_even conjugate conjugate_twice
    intro Z hz
    obtain ⟨hn,hZ⟩ := mem_erase.mp hz
    have hc := (ha Z).mp hZ
    constructor
    · refine mem_erase.mpr ⟨?_,(ha _).mpr hc.conj⟩
      intro he
      have he' := congrArg conjugate he
      simp only [conjugate_twice,conjugate_lift] at he'
      exact hn he'
    intro he
    have hm := real_of_fixed he
    have hh := hu _ (score_lift_iff.mp (hm.symm ▸ hc))
    exact hn (hm.symm.trans (congrArg lift hh))
  have := card_erase_add_one hx
  exact Nat.odd_iff.mpr (by omega)

theorem odd_near (h : Symmetric L) :
    ∀ᶠ S in 𝓝 (1 : Mat ι), ∀ d, Count L S d → Odd d :=
  (unique_real h).mono fun _ hx _ ↦ count_odd hx

end DegreeInvariants.Affine
