module

public import DegreeInvariants.ScoreBrackets

/-!
# Recovering coordinates by interval arithmetic

For a covariance score the radial equation ∑ hᵢ xᵢ = 5 gives the
scale. The only other division outside the five linear forms is the
second chart coordinate on the certified univariate representation.
-/

@[expose] public section
namespace DegreeInvariants.Eliminant
open Finset

def Covariance (s : Input) := s.j = 1 ∧ ∀ i, s.l i = 1

namespace Box
def total (v : I → Box) := v 0 + v 1 + v 2 + v 3 + v 4

theorem total_ok {v : I → Box} {x : I → ℝ} (h : ∀ i, (v i).holds (x i)) :
    (total v).holds (∑ i, x i) := by
  rw [Fin.sum_univ_five]
  exact ((((h 0).plus (h 1)).plus (h 2)).plus (h 3)).plus (h 4)

def other (b : Box) (d : Plan) := b.horner d.num * (b.horner d.den)⁻¹
def line (b : Box) (d : Plan) (s : Input) (i : I) :=
  lift 1 + b * lift (s.x i) + b.other d * lift (s.y i)
def radial (b : Box) (d : Plan) (s : Input) :=
  total fun i ↦ lift (s.h i) * (b.line d s i)⁻¹
def coordinates (b : Box) (d : Plan) (s : Input) (i : I) :=
  lift 5 * (b.radial d s)⁻¹ * (b.line d s i)⁻¹

def divisions (b : Box) (d : Plan) (s : Input) : Bool :=
  (b.horner d.den).apart && decide (∀ i, (b.line d s i).apart) && (b.radial d s).apart

end Box
variable {s : Input} {d : Plan} {m : ℕ} {X : Raw ℝ} {b : Box}

theorem Covariance.euler (h : Covariance s) (hx : s.raw X) :
    ∑ i, (s.h i:ℝ) * X.x i = 5 := by
  have q := hx.2
  have e (i : I) :
      (s.h i:ℝ) * X.x i - 1 =
        X.u * s.score X i + X.v * ((s.x i:ℝ) * s.score X i) +
          X.w * ((s.y i:ℝ) * s.score X i) := by
    rw [Input.score,h.1,pow_one,h.2 i,Int.cast_one]
    linear_combination (1-(s.h i:ℝ) * X.x i) * hx.1 i
  have ht := sum_congr (s₁ := univ) rfl fun i _ ↦ e i
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    q.1,q.2.1,q.2.2] at ht
  simp [I] at ht
  linarith

theorem Certified.boxes (h : Certified s d m) (hs : s.Valid ℝ) (hc : Covariance s)
    (hx : s.raw X) (hb : b.holds X.project) (ho : b.divisions d s) (i : I) :
    (b.coordinates d s i).holds (X.x i) := by
  simp only [Box.divisions,Bool.and_eq_true,decide_eq_true_eq] at ho
  obtain ⟨⟨hd,hl⟩,ha⟩ := ho
  have hn := hb.horner d.den
  have hr : (b.other d).holds X.other := by
    have he := (h.projects hs hx).2
    have eq : X.other = val X.project d.num * (val X.project d.den)⁻¹ :=
      (eq_div_iff (hn.ne hd)).mpr he
    rw [eq]
    exact (hb.horner _).mul (hn.inv hd)
  let f := s.form X.project X.other
  have hf (j : I) : (b.line d s j).holds (f j) := by
    have h1 := Box.lift_ok 1
    rw [Int.cast_one] at h1
    exact (h1.plus (hb.mul (Box.lift_ok _))).plus (hr.mul (Box.lift_ok _))
  have hi (j : I) := (hf j).inv (hl j)
  have ht (j : I) : X.x j = X.size * (f j)⁻¹ := by
    rw [← div_eq_mul_inv]
    exact (eq_div_iff ((hf j).ne (hl j))).mpr (hx.link hs j)
  let v := ∑ j, (s.h j:ℝ)*(f j)⁻¹
  have hv : (b.radial d s).holds v := Box.total_ok fun j ↦ (Box.lift_ok _).mul (hi j)
  have scale : X.size = 5 * v⁻¹ := by
    rw [← div_eq_mul_inv]
    apply (eq_div_iff (hv.ne ha)).mpr
    unfold v
    rw [mul_sum,← hc.euler hx]
    exact sum_congr rfl fun j _ ↦ by rw [ht j]; ring
  rw [ht i,scale]
  have h5 := Box.lift_ok 5
  norm_num at h5
  exact (h5.mul (hv.inv ha)).mul (hi i)

end DegreeInvariants.Eliminant
