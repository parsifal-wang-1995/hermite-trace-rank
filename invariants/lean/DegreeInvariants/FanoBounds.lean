module

public import DegreeInvariants.MixedLattice
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Abel

/-!
# A field-independent linear rank inequality

The two vector-space arguments use respectively 2 = 0 and
injectivity of multiplication by 2. The final test is the same
linear form over every field, without any general position or
incidence hypotheses on the eight input subspaces.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.MixedLinear
open Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A B C D E F G H : Submodule K V}

private theorem mem_sup_add {x y : V} (hx : x ∈ A) (hy : y ∈ B) : x+y ∈ A⊔B :=
  mem_sup.mpr ⟨x,hx,y,hy,rfl⟩

theorem decompose {w : V} (hw : w ∈ core A B C D E F G) :
    ∃ d ∈ D, ∃ e ∈ E, ∃ z ∈ F,
      w-d ∈ A ∧ w-e ∈ B ∧ w-z ∈ C ∧
      d ∈ B⊔C ∧ e ∈ A⊔C ∧ z ∈ A⊔B ∧
      d+e+z-(w+w) ∈ err A B C := by
  obtain ⟨⟨⟨_,h1⟩,h2⟩,h3⟩ := hw
  obtain ⟨a,ha,d,⟨hd,hd'⟩,hD⟩ := mem_sup.mp h1
  obtain ⟨b,hb,e,⟨he,he'⟩,hE⟩ := mem_sup.mp h2
  obtain ⟨c,hc,z,⟨hz,hz'⟩,hF⟩ := mem_sup.mp h3
  have hdA : w-d ∈ A := by rw [← hD,add_sub_cancel_right]; exact ha
  have heB : w-e ∈ B := by rw [← hE,add_sub_cancel_right]; exact hb
  have hzC : w-z ∈ C := by rw [← hF,add_sub_cancel_right]; exact hc
  refine ⟨d,hd,e,he,z,hz,hdA,heB,hzC,hd',he',hz',⟨?_,?_⟩,?_⟩
  · rw [show d+e+z-(w+w) = z - ((w-d)+(w-e)) by abel]
    exact (A⊔B).sub_mem hz' (mem_sup_add hdA heB)
  · rw [show d+e+z-(w+w) = e - ((w-d)+(w-z)) by abel]
    exact (A⊔C).sub_mem he' (mem_sup_add hdA hzC)
  rw [show d+e+z-(w+w) = d - ((w-e)+(w-z)) by abel]
  exact (B⊔C).sub_mem hd' (mem_sup_add heB hzC)

theorem even_containment (two : (2:K) = 0) :
    core A B C D E F G ≤ (E ⊓ ((D⊔F)⊔err A B C)) ⊔ B := by
  intro w hw
  obtain ⟨d,hd,e,he,z,hz,_,hb,_,_,_,_,hu⟩ := decompose hw
  rw [← two_smul K w,two,zero_smul,sub_zero] at hu
  have h1 : e ∈ (D⊔F)⊔err A B C := by
    have hneg := (D⊔F).neg_mem (mem_sup_add hd hz)
    have hsum := mem_sup_add hneg hu
    rwa [show -(d+z)+(d+e+z) = e by abel] at hsum
  rw [show w = e + (w-e) by abel]
  exact mem_sup_add (show e ∈ E ⊓ ((D⊔F)⊔err A B C) from ⟨he,h1⟩) hb

theorem odd_containment (two : (2:K) ≠ 0) :
    core A B C D E F G ≤ (A⊓wide A B C D E F)⊔(B⊔C) ∧
    core A B C D E F G ≤ (B⊓wide A B C D E F)⊔(A⊔C) ∧
    core A B C D E F G ≤ (C⊓wide A B C D E F)⊔(A⊔B) := by
  let Y := wide A B C D E F
  have all (w : V) (hw : w ∈ core A B C D E F G) :
      w ∈ (A⊓Y)⊔(B⊔C) ∧ w ∈ (B⊓Y)⊔(A⊔C) ∧ w ∈ (C⊓Y)⊔(A⊔B) := by
    obtain ⟨d,hd,e,he,z,hz,ha,hb,hc,hbc,hac,hab,hu⟩ := decompose hw
    have h1 : w+w ∈ Y := by
      have hs := mem_sup_add (mem_sup_add (mem_sup_add hd he) hz) ((err A B C).neg_mem hu)
      rwa [show d+e+z+ -(d+e+z-(w+w)) = w+w by abel] at hs
    have hy : w ∈ Y := by
      rw [← two_smul K w] at h1
      simpa only [inv_smul_smul₀ two] using Y.smul_mem (2:K)⁻¹ h1
    have hd' : d ∈ Y := (show D ≤ Y from le_sup_of_le_left
      (le_sup_of_le_left le_sup_left)) hd
    have he' : e ∈ Y := (show E ≤ Y from le_sup_of_le_left
      (le_sup_of_le_left le_sup_right)) he
    have hz' : z ∈ Y := (show F ≤ Y from le_sup_of_le_left le_sup_right) hz
    exact ⟨mem_sup.mpr ⟨w-d,⟨ha,Y.sub_mem hy hd'⟩,d,hbc,sub_add_cancel _ _⟩,
      mem_sup.mpr ⟨w-e,⟨hb,Y.sub_mem hy he'⟩,e,hac,sub_add_cancel _ _⟩,
      mem_sup.mpr ⟨w-z,⟨hc,Y.sub_mem hy hz'⟩,z,hab,sub_add_cancel _ _⟩⟩
  exact ⟨fun w hw ↦ (all w hw).1,fun w hw ↦ (all w hw).2.1,fun w hw ↦ (all w hw).2.2⟩

variable [FiniteDimensional K V]

def dimension (U : Submodule K V) : ℝ := Module.finrank K U

theorem dimension_regular : Regular (dimension (K := K) (V := V)) := by
  refine ⟨fun x ↦ Nat.cast_nonneg _,fun _ _ he ↦ Nat.cast_le.mpr (finrank_mono he),?_⟩
  intro x y
  unfold dimension
  exact_mod_cast finrank_sup_add_finrank_inf_eq x y

theorem field_inequality (A B C D E F G H : Submodule K V) :
    violation dimension A B C D E F G H ≤ 0 := by
  have h := dimension_regular (K := K) (V := V)
  by_cases two : (2:K) = 0
  · exact h.glue_even H (h.even_end (even_containment two))
  obtain ⟨ha,hb,hc⟩ := odd_containment (A := A) (B := B) (C := C)
    (D := D) (E := E) (F := F) (G := G) two
  exact h.glue_odd H (h.odd_end ha hb hc)

end DegreeInvariants.MixedLinear
