module

public import DegreeInvariants.Initial
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# A rational sheet has no zero or pole away from zero and infinity

The same argument works for every power h ≥ 2. Fix a nonzero point r.
An arbitrary first-order perturbation of the constants sends X − r to
a square-zero element when X is held fixed. Hence it lifts the initial
rows. Their logarithmic Jacobian is injective but kills ord(P) − ord(Q).
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets
open Polynomial TrivSqZeroExt
variable {F I : Type*} [Field F] {J : I → Type*}

private theorem fixed_parameter (r : F) {h : ℕ} (hh : 2 ≤ h)
    (φ : F →+* TrivSqZeroExt F F) (base : ∀ x, (φ x).fst = x) :
    ∃ g : F[X] →+* TrivSqZeroExt F F, (∀ x, g (C x) = φ x) ∧ g X = inl r ∧
      g (X - C r) ^ h = 0 ∧ ∀ f, (g f).fst = eval r f := by
  let g := eval₂RingHom φ (inl r)
  have gc : ∀ x, g (C x) = φ x := fun _ => eval₂_C _ _
  have gx : g X = inl r := eval₂_X _ _
  have reduce : (fstHom ℤ F F).toRingHom.comp g = evalRingHom r := by
    apply Polynomial.ringHom_ext
    · intro a
      change (g (C a)).fst = eval r (C a)
      rw [gc,base,eval_C]
    · change (g X).fst = eval r X
      rw [gx,fst_inl,eval_X]
  refine ⟨g,gc,gx,?_,fun f => DFunLike.congr_fun reduce f⟩
  have hz : (g (X - C r)).fst = 0 := by rw [map_sub,gx,gc,fst_sub,base,fst_inl,sub_self]
  apply pow_eq_zero_of_le hh
  rw [pow_two]
  apply TrivSqZeroExt.ext <;>
    simp only [fst_mul,snd_mul,hz,fst_zero,snd_zero,zero_mul,MulOpposite.op_zero,zero_smul,zero_add]

variable [Fintype I] [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
namespace Data
variable {D : Data F J} {w : ∀ i, J i → ℕ} {h : ℕ} {P Q : I → F[X]}

omit [∀ i, Nonempty (J i)] in
private theorem normal_zero [CharZero F] {p q d : I → ℕ}
    {T : ∀ i, J i → F}
    (val : ∀ i, ∑ j ∈ face (D.level w 0 p q) d i, T i j = 0)
    (inj : Function.Injective (D.jacobian (face (D.level w 0 p q) d) T)) :
    p = q := by
  let x : I → F := fun v => (p v : F) - q v
  let C₀ := ∑ v, (D.d v : F) * q v
  have zero : x = 0 := by
    apply inj
    rw [map_zero]
    funext i
    change ∑ j ∈ face (D.level w 0 p q) d i, T i j * weight (D.α i j) x = 0
    calc
      _ = ∑ j ∈ face (D.level w 0 p q) d i, T i j * ((d i : F) - C₀) := by
        refine Finset.sum_congr rfl fun j hj => congrArg (T i j * ·) ?_
        have he := (Finset.mem_filter.mp hj).2
        simp only [level,zero_mul,zero_add] at he
        rw [← he, height_cast (D.bound i j)]
        change weight (D.α i j) x = C₀ + weight (D.α i j) x - C₀
        exact (add_sub_cancel_left _ _).symm
      _ = 0 := by rw [← Finset.sum_mul, val, zero_mul]
  funext v
  have eq : (p v : F) - q v = 0 := congrFun zero v
  exact Nat.cast_injective (R := F) (sub_eq_zero.mp eq)

/-- No cancellation assumptions are imposed on P and Q here. -/
theorem cleared.same_multiplicity [CharZero F] (sol : D.cleared w h P Q)
    (gen : Vary D.c) (hh : 2 ≤ h) (hp : ∀ v, P v ≠ 0) (hq : ∀ v, Q v ≠ 0)
    {r : F} (hr : r ≠ 0) (v : I) :
    rootMultiplicity r (P v) = rootMultiplicity r (Q v) := by
  let p := fun i => rootMultiplicity r (P i)
  let q := fun i => rootMultiplicity r (Q i)
  choose U hU u using fun i => exists_eq_pow_rootMultiplicity_mul_and_not_dvd (P i) (hp i) r
  choose V hV t using fun i => exists_eq_pow_rootMultiplicity_mul_and_not_dvd (Q i) (hq i) r
  obtain ⟨d,lo,hs⟩ := has_face (D.level w 0 p q)
  have hu : ∀ i, eval r (U i) ^ h ≠ 0 := fun i =>
    pow_ne_zero _ fun e => u i (dvd_iff_isRoot.mpr e)
  have hv : ∀ i, eval r (V i) ^ h ≠ 0 := fun i =>
    pow_ne_zero _ fun e => t i (dvd_iff_isRoot.mpr e)
  have hb : ∀ i j, (r ^ w i j) ^ h ≠ 0 := fun _ _ => pow_ne_zero _ (pow_ne_zero _ hr)
  have both := simple gen hu hv hb hs (by
    intro φ base
    obtain ⟨g,gc,gx,kill,red⟩ := fixed_parameter r hh φ base
    refine ⟨fun i => g (U i) ^ h, fun i => g (V i) ^ h,
      fun i => ?_, fun i => ?_, ?_⟩
    · rw [fst_pow,red]
    · rw [fst_pow,red]
    · exact sol.initial_rows (X_sub_C_ne_zero r) (by simp) hU hV lo φ g gc kill gx)
  exact congrFun (normal_zero both.1 both.2) v

/-- For a reduced fraction, equal multiplicities force both to be zero. -/
theorem cleared.nonzero_at [CharZero F] (sol : D.cleared w h P Q)
    (gen : Vary D.c) (hh : 2 ≤ h) (hp : ∀ v, P v ≠ 0) (hq : ∀ v, Q v ≠ 0)
    (red : ∀ v, IsCoprime (P v) (Q v)) {r : F} (hr : r ≠ 0) (v : I) :
    eval r (P v) ≠ 0 ∧ eval r (Q v) ≠ 0 := by
  have eq : eval r (P v) = 0 ↔ eval r (Q v) = 0 := by
    change (P v).IsRoot r ↔ (Q v).IsRoot r
    rw [← rootMultiplicity_pos (hp v), ← rootMultiplicity_pos (hq v),
      sol.same_multiplicity gen hh hp hq hr]
  have no : eval r (P v) ≠ 0 := by
    intro zero
    obtain ⟨a,b,h⟩ := red v
    have := congrArg (eval r) h
    simp [zero,eq.mp zero] at this
  exact ⟨no,mt eq.mpr no⟩

end Data
end DegreeInvariants.Sheets
