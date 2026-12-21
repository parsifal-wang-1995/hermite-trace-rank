module

public import DegreeInvariants.SturmLists

/-!
# Verified division and the signed remainder sequence

A checked step of the integer computation realizes the next negated
remainder, up to multiplication by a positive real. The signs at either
infinity are unchanged under these independent positive rescalings.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Sturm
open Polynomial Mathlib.Tactic.RealRootCount SignType

variable {p q : List ℤ} {s : SturmStep ℤ}

theorem good_step (h : s.check p q = true) :
    0 < (s.a:ℝ) ∧ 0 < (s.c:ℝ) ∧ coeffLead q ≠ 0 ∧
       (interpret s.r).degree < (interpret q).degree ∧
       C (s.c:ℝ)*interpret s.r +
           (C (s.a:ℝ)*interpret p + interpret s.b * interpret q) = 0 := by
  simp only [SturmStep.check,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨⟨ha,hc⟩,hq⟩,hl⟩,hz⟩ := h
  refine ⟨by exact_mod_cast ha,by exact_mod_cast hc,hq,?_,?_⟩
  · rw [degree_eq_natDegree (regular hq),height hq]
    apply (bound _).trans_le
    exact_mod_cast (show s.r.length ≤ q.length-1 by omega)
  · simpa only [scaled,product] using zero_list hz

theorem change {P Q R B : ℝ[X]} {a b x y : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (hd : R.degree < Q.degree)
    (he : C b * R + (C a * P + B * Q) = 0) :
    -(C x * P) % (C y * Q) = C (x/a*b) * R := by
  have hh : C a * P = -(B*Q+C b * R) := by
    linear_combination he
  have h₁ : C (x/a)*C a = C x := by rw [← map_mul,div_mul_cancel₀ _ ha.ne']
  have h₂ : C (x/a/y) * C y = C (x/a) := by rw [← map_mul,div_mul_cancel₀ _ hy.ne']
  have h₃ : -(C x * P) = (C (x/a/y) * B) * (C y * Q) + C (x/a*b) * R := by
    rw [← h₁,mul_assoc,hh,map_mul C (x/a) b]
    conv_rhs =>
      lhs
      rw [mul_mul_mul_comm, h₂]
    ring
  rw [h₃]
  apply Polynomial.mul_add_mod_of_degree_lt
  rwa [degree_C_mul (by positivity : x/a*b ≠ 0),degree_C_mul hy.ne']

theorem step {x y : ℝ} (h : s.check p q = true) (hx : 0 < x) (hy : 0 < y) :
    coeffLead q ≠ 0 ∧ ∃ z : ℝ, 0 < z ∧
      -(C x * interpret p) % (C y * interpret q) = C z * interpret s.r := by
  obtain ⟨ha,hb,hq,hd,he⟩ := good_step h
  exact ⟨hq,_, by positivity,change ha hb hx hy hd he⟩

/-- Transport any sign rule compatible with positive scaling of the entries. -/
theorem transport (g : ℝ[X] → SignType) (f : List ℤ → SignType)
    (link : ∀ t : List ℤ, coeffLead t ≠ 0 → ∀ x : ℝ, 0 < x →
             g (C x * interpret t) = f t)
    {ss : List (SturmStep ℤ)} {ps : List (List ℤ)}
    {x y : ℝ} (hp : coeffLead p ≠ 0) (hx : 0 < x) (hy : 0 < y)
    (h : sturmEntries? p q ss = some ps) :
    (sturmSeq (C x * interpret p) (C y * interpret q)).map g = ps.map f := by
  induction ss generalizing p q ps x y with
  | nil =>
    cases q with
    | nil =>
      simp only [sturmEntries?,Option.some.injEq] at h
      rw [← h,nil,mul_zero,sturmSeq_zero_right,
        ite_eq_right (mul_ne_zero (C_ne_zero.mpr hx.ne') (regular hp))]
      simp only [List.map_cons,List.map_nil,link _ hp _ hx]
    | cons => simp [sturmEntries?] at h
  | cons s ss ih =>
    rw [sturmEntries?] at h
    split at h
    next hh =>
      obtain ⟨hq,z,hz,he⟩ := step hh hx hy
      obtain ⟨qs,hqs,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [sturmSeq_cons (mul_ne_zero (C_ne_zero.mpr hx.ne') (regular hp)),
        List.map_cons,he,ih hq hy hz hqs,List.map_cons,link _ hp _ hx]
    next => contradiction

end DegreeInvariants.Sturm
