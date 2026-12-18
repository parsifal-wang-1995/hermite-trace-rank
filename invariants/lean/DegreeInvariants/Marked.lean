module

public import DegreeInvariants.Profile

/-!
# Recovering all exponent differences in one integral basis

The test supplies the full lattice, including its index in its saturation.
Nonnegative weight queries suffice. A row shift makes any signed query
nonnegative without changing the differences.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets.Data
variable {F I : Type} [Field F] [Fintype I] {J : I → Type}
  (D : Data F J) (ref : ∀ i, J i)

/-- Matrix whose rows are the marked exponent differences. -/
def differences : (I → ℤ) →ₗ[ℤ] (∀ i, J i → ℤ) where
  toFun v i j := (∑ k, (D.α i j k:ℤ) * v k) - ∑ k, (D.α i (ref i) k:ℤ) * v k
  map_add' x y := by
    funext i j
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' a y := by
    funext i j
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum,
      mul_left_comm a]

def centered (w : ∀ i, J i → ℕ) (i : I) (j : J i) : ℤ := (w i j : ℤ) - w i (ref i)

omit [Field F] in
theorem image_of_test (w : ∀ i, J i → ℕ) :
    centered ref w ∈ (D.differences ref).range ↔ D.rescalable w := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨fun i => (w i (ref i):ℤ) - ∑ k, (D.α i (ref i) k:ℤ) * v k, v, fun i j => ?_⟩
    have eq := congrFun (congrFun hv i) j
    simp only [differences,LinearMap.coe_mk,AddHom.coe_mk,centered] at eq
    dsimp only
    omega
  · rintro ⟨b,v,hv⟩
    refine ⟨v,funext fun i => funext fun j => ?_⟩
    simp only [differences,LinearMap.coe_mk,AddHom.coe_mk,centered,hv]
    ring

variable [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]

omit [Field F] in
theorem image_detected (x : ∀ i, J i → ℤ) (hx : x ∈ (D.differences ref).range) :
    ∃ w, centered ref w = x ∧ D.rescalable w := by
  choose l _ lower using fun i => Finset.exists_min_image Finset.univ (x i) Finset.univ_nonempty
  let w := fun i j => (x i j - x i (l i)).toNat
  have hw : ∀ i j, (w i j : ℤ) = x i j - x i (l i) :=
    fun i j => Int.toNat_of_nonneg (sub_nonneg.mpr (lower i j (Finset.mem_univ j)))
  have eq : centered ref w = x := by
    funext i j
    have hz : x i (ref i) = 0 := by
      obtain ⟨v,rfl⟩ := hx
      simp [differences]
    rw [centered,hw,hw,hz]
    ring
  exact ⟨w,eq,(D.image_of_test ref w).mp (eq.symm ▸ hx)⟩

variable [CharZero F]

/-- Positivity gives a torus point. Simplicity there forces full column
rank of the exponent differences, without a separate span assumption. -/
theorem differences_injective (gen : D.generic) (pos : 0 < Nat.card D.Roots) :
    Function.Injective (D.differences ref) := by
  obtain ⟨y,nz,sol⟩ := (Nat.card_pos_iff.mp pos).1.some
  obtain ⟨val,inj⟩ := constant_simple gen nz sol
  let T := D.value y (fun _ => 1) (fun _ _ => 1)
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro v hv
  let z := fun i => (v i : F)
  have he (i : I) (j : J i) : weight (D.α i j) z = weight (D.α i (ref i)) z := by
    have e := congrFun (congrFun hv i) j
    simp only [differences,LinearMap.coe_mk,AddHom.coe_mk,Pi.zero_apply,sub_eq_zero] at e
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,weight,z] using
      congrArg (Int.cast (R := F)) e
  have hz : z = 0 := by
    apply inj
    rw [map_zero]
    funext i
    change (∑ j, T i j * weight (D.α i j) z) = 0
    calc
      _ = ∑ j, T i j * weight (D.α i (ref i)) z :=
        Finset.sum_congr rfl fun j _ => by rw [he i j]
      _ = 0 := by rw [← Finset.sum_mul]; exact mul_eq_zero_of_left (val i) _
  funext i
  exact Int.cast_injective (α := F) (by rw [Pi.zero_apply,Int.cast_zero]; exact congrFun hz i)

variable [IsAlgClosed F] {G : Type} [Field G] [CharZero G] [IsAlgClosed G] {h : ℕ}

theorem detected_range (gen : D.generic) (pos : 0 < Nat.card D.Roots)
    (hh : 2 ≤ h) (x : ∀ i, J i → ℤ) :
    x ∈ (D.differences ref).range ↔
    ∃ w, centered ref w = x ∧ D.profile gen h w = D.profile gen h 0 := by
  constructor
  · intro hx
    obtain ⟨w,e,hw⟩ := D.image_detected ref x hx
    exact ⟨w,e,(D.rank_minimum gen pos hh w).mpr hw⟩
  · rintro ⟨w,rfl,test⟩
    exact (D.image_of_test ref w).mpr ((D.rank_minimum gen pos hh w).mp test)

/-- Two actual generic systems with the same marked minimum-rank queries
have the same exponent differences up to a common element of GL(I, ℤ).
The systems can even be over different algebraically closed fields. -/
theorem recover_marked (B : Data G J) (gen : D.generic) (gen' : B.generic)
    (pos : 0 < Nat.card D.Roots) (pos' : 0 < Nat.card B.Roots) (hh : 2 ≤ h)
    (same : ∀ w, D.profile gen h w = D.profile gen h 0 ↔ B.profile gen' h w = B.profile gen' h 0) :
    ∃ e : (I → ℤ) ≃ₗ[ℤ] (I → ℤ), ∀ v, D.differences ref (e v) = B.differences ref v := by
  apply equal_ranges (D.differences_injective ref gen pos) (B.differences_injective ref gen' pos')
  ext x
  rw [D.detected_range ref gen pos hh, B.detected_range ref gen' pos' hh]
  exact exists_congr fun w => and_congr_right fun _ => same w

end DegreeInvariants.Sheets.Data
