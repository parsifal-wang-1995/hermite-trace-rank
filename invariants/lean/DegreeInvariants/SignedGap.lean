module

public import DegreeInvariants.GapRecovery
public import DegreeInvariants.WhitneyTable

/-!
# Signed integration of marked evaluation values

Euler characteristics can have either sign. We prove injectivity
on arbitrary integer coefficient tables, including those represented
by a finite family of multivariate polynomials.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Gap
open Finset

variable {ι : Type} {D : ℕ}

def total (code : ι → ListOfOrders D) (c : ι → ℤ) (S : Finset ι) :=
  ∑ i ∈ S, (c i : ℝ) * price (Real.exp (-2)) (code i)

theorem integral_zero (hd : 0 < D) (code : ι → ListOfOrders D)
    (he : Function.Injective code) (c : ι → ℤ) (S : Finset ι)
    (h : total code c S = 0) : ∀ i ∈ S, c i = 0 := by
  classical
  intro i hi
  by_contra hn
  let T := S.filter fun j ↦ c j ≠ 0
  let d : ListOfOrders D → ℤ := Function.extend code c (fun _ ↦ 0)
  have hm (i : ι) : d (code i) = c i := he.extend_apply _ _ i
  have ht : (T.image code).Nonempty := ⟨code i,mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hn⟩,rfl⟩⟩
  apply independent hd (Real.exp_pos (-2)) scale_transcendental (T.image code) ht d
  · intro b hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    rw [hm]
    exact (mem_filter.mp hj).2
  rw [sum_image he.injOn]
  simp only [hm]
  rw [sum_subset (show T ⊆ S from filter_subset _ _) _]
  · exact h
  intro j hj hj'
  have hz : c j = 0 := by
    by_contra hc
    exact hj' (mem_filter.mpr ⟨hj,hc⟩)
  simp [hz]

theorem signed_recovery (hd : 0 < D) (code : ι → ListOfOrders D)
    (he : Function.Injective code) {a b : ι → ℤ} {S T : Finset ι}
    (ha : ∀ i, i ∉ S → a i = 0) (hb : ∀ i, i ∉ T → b i = 0)
    (h : total code a S = total code b T) : a = b := by
  classical
  have change_set (c : ι → ℤ) (U : Finset ι) (hs : U ⊆ S ∪ T)
      (hc : ∀ i, i ∉ U → c i = 0) : total code c U = total code c (S ∪ T) := by
    exact sum_subset hs (fun i _ hn ↦ by simp [hc i hn])
  rw [change_set a S subset_union_left ha,change_set b T subset_union_right hb] at h
  have hz : total code (fun i ↦ a i - b i) (S ∪ T) = 0 := by
    simpa only [total,Int.cast_sub,sub_mul,sum_sub_distrib] using sub_eq_zero.mpr h
  funext i
  by_cases h' : i ∈ S ∪ T
  · exact sub_eq_zero.mp (integral_zero hd code he _ _ hz i h')
  rw [ha i (fun hi ↦ h' (mem_union_left _ hi)),hb i (fun hi ↦ h' (mem_union_right _ hi))]

variable {α γ : Type} [Fintype α] [DecidableEq α] [DecidableEq γ]

abbrev Index (α γ : Type) := α × (γ →₀ ℕ)

def coeffs (P : α → MvPolynomial γ ℤ) (i : Index α γ) := (P i.1).coeff i.2

def terms (P : α → MvPolynomial γ ℤ) : Finset (Index α γ) :=
  univ.biUnion fun a ↦ (P a).support.image (fun b ↦ (a,b))

theorem outside (P : α → MvPolynomial γ ℤ) (i : Index α γ)
    (h : i ∉ terms P) : coeffs P i = 0 := by
  by_contra hn
  apply h
  exact mem_biUnion.mpr ⟨i.1,mem_univ _,mem_image.mpr
    ⟨i.2,MvPolynomial.mem_support_iff.mpr hn,rfl⟩⟩

def pack (code : Index α γ → ListOfOrders D) (P : α → MvPolynomial γ ℤ) :=
  total code (coeffs P) (terms P)

theorem pack_injective (hd : 0 < D) {code : Index α γ → ListOfOrders D}
    (he : Function.Injective code) : Function.Injective (pack code) := by
  intro P Q hp
  have h := signed_recovery hd code he (outside P) (outside Q) hp
  funext a
  apply MvPolynomial.ext
  intro v
  exact congrFun h (a,v)

end DegreeInvariants.Gap
