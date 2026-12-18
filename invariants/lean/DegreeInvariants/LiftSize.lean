module

public import DegreeInvariants.PointCount

/-!
# The size of a power lift

Let D be the number of distinct torus roots of a generic square system.
For all weight functions the lifted quotient has dimension h^n D.
No mixed-volume computation or nondegeneracy hypothesis is used here.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sheets.Data
open Module Polynomial
variable {K I : Type*} [Field K] [Fintype I] {J : I → Type*}
  [∀ i, Fintype (J i)] (D : Data K J)

def power (h : ℕ) : Data K J where
  c := D.c
  α i j v := D.α i j v * h
  d v := D.d v * h
  bound i j v := Nat.mul_le_mul_right h (D.bound i j v)

theorem power_eq (h : ℕ) (y : I → K) :
    (D.power h).constantSystem y ↔ D.constantSystem (fun v => y v ^ h) := by
  simp only [constantSystem,power]
  have e (n : ℕ) (x : K) : x ^ (n*h) = (x^h)^n := by rw [Nat.mul_comm,pow_mul]
  simp only [e]

theorem power_lifts {h : ℕ} (hh : 0 < h) :
    Nonempty ((D.power h).Roots ≃ (Σ x : D.Roots, ∀ i, {t : K // t^h = x.val i})) := by
  let f : (D.power h).Roots → (Σ x : D.Roots, ∀ i, {t : K // t^h = x.val i}) :=
    fun y => ⟨⟨fun i => y.val i ^ h, fun i => pow_ne_zero _ (y.property.1 i),
      (D.power_eq h y.val).mp y.property.2⟩,fun i => ⟨y.val i,rfl⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro a b e
    exact Subtype.ext (funext fun i => congrArg (fun z => (z.2 i).val) e)
  · rintro ⟨x,u⟩
    let y := fun i => (u i).val
    have nz (i) : y i ≠ 0 := by
      intro he
      have eq : y i ^ h = x.val i := (u i).property
      exact x.property.1 i (eq.symm.trans (by rw [he,zero_pow hh.ne']))
    have val : (fun i => y i ^ h) = x.val := funext fun i => (u i).property
    have sys : (D.power h).constantSystem y :=
      (D.power_eq h y).mpr (by rw [val]; exact x.property.2)
    let z : (D.power h).Roots := ⟨y,nz,sys⟩
    have ex : (f z).1 = x := Subtype.ext val
    refine ⟨z, Sigma.ext ex ?_⟩
    have aux : ∀ (a b : D.Roots) (ha : a = b) (r : ∀ i, {t : K // t^h = a.val i})
        (s : ∀ i, {t : K // t^h = b.val i}), (∀ i, (r i).val = (s i).val) → HEq r s := by
      rintro a _ rfl r s e
      exact heq_of_eq (funext fun i => Subtype.ext (e i))
    exact aux _ _ ex _ _ (fun _ => rfl)

omit [Fintype I] [∀ i, Fintype (J i)] in
private theorem root_choices [CharZero K] [IsAlgClosed K] {h : ℕ} (hh : 0 < h)
    {x : K} (hx : x ≠ 0) : Nonempty ({t : K // t^h = x} ≃ Fin h) := by
  classical
  let s := nthRoots h x
  have nodup : s.Nodup := nodup_roots (separable_X_pow_sub_C x (Nat.cast_ne_zero.mpr hh.ne') hx)
  have count : Fintype.card ↥s.toFinset = h := by
    rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup nodup]
    exact (IsAlgClosed.splits (X ^ h - C x)).natDegree_eq_card_roots.symm.trans
      (natDegree_X_pow_sub_C _)
  have e : {t : K // t^h = x} ≃ ↥s.toFinset :=
    Equiv.subtypeEquivRight (fun t => by simp only [s,Multiset.mem_toFinset,mem_nthRoots hh])
  exact ⟨e.trans (Fintype.equivFinOfCardEq count)⟩

variable [CharZero K] [IsAlgClosed K]

theorem card_power {h : ℕ} (hh : 0 < h) :
    Nat.card (D.power h).Roots = h ^ Fintype.card I * Nat.card D.Roots := by
  obtain ⟨e⟩ := D.power_lifts hh
  let g (x : D.Roots) : (∀ i, {t : K // t^h = x.val i}) ≃ (I → Fin h) :=
    Equiv.piCongrRight (fun i => Classical.choice (root_choices hh (x.property.1 i)))
  let eq := (e.trans (Equiv.sigmaCongrRight g)).trans (Equiv.sigmaEquivProd _ _)
  rw [Nat.card_congr eq,Nat.card_prod,Nat.card_fun,Nat.card_fin,
    Nat.card_eq_fintype_card (α := I),mul_comm]

variable [∀ i, Nonempty (J i)]

/-- N = h^n D, with D the original number of distinct torus points.
The generic coefficient comparison is over the field of indeterminates. -/
theorem lift_size (gen : D.generic) {h : ℕ} (hh : 0 < h) (w : ∀ i, J i → ℕ) :
    finrank (RatFunc K) (D.twist w h).Torus = h ^ Fintype.card I * Nat.card D.Roots := by
  have gp : (D.power h).generic := gen
  rw [← D.card_power hh,(D.power h).count_roots gp,
    (D.twist w h).generic_dimension (D.twist_generic gen w h),
    (D.power h).generic_dimension gp]
  rfl

end DegreeInvariants.Sheets.Data
