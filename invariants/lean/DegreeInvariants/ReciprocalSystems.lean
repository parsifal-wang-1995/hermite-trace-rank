module

public import DegreeInvariants.PlaneLift

/-!
# The original reciprocal equations and their normalized form

The five coordinates x_i are part of a solution. The first reciprocal
linear form is u, hence x_0 is invertible. Set t = x_0, z = tv and r = tw.
The two additional unknowns in the normalized equations come from the
kernel of the matrix with rows 1, x and y in the input.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Eliminant
open Finset

@[ext]
structure Raw (K : Type*) where
  x : I → K
  u : K
  v : K
  w : K

section
variable {K : Type*} [CommRing K] {s : Input} {X : Raw K} {z r t a b : K}

def Input.orthogonal (s : Input) (f : I → K) : Prop :=
  ∑ i, f i = 0 ∧ ∑ i, (s.x i:K) * f i = 0 ∧ ∑ i, (s.y i:K) * f i = 0

structure Input.Valid (s : Input) (K : Type*) [CommRing K] : Prop where
  baseX : s.x 0 = 0
  baseY : s.y 0 = 0
  high : ∀ i, s.h i ≠ 0
  gale : ∀ f : I → K, s.orthogonal f ↔ ∃ a b : K, ∀ i, f i = s.c i * a + s.e i * b

def Input.score (s : Input) (X : Raw K) (i : I) :=
  (s.h i * X.x i - s.l i) * X.x i ^ s.j

def Input.raw (s : Input) (X : Raw K) : Prop :=
  (∀ i, X.x i * (X.u + X.v * s.x i + X.w * s.y i) = 1) ∧ s.orthogonal (s.score X)

def Raw.size (X : Raw K) := X.x 0
def Raw.project (X : Raw K) := X.size * X.v
def Raw.other (X : Raw K) := X.size * X.w

theorem Input.raw.base (hs : s.Valid K) (h : s.raw X) : X.size * X.u = 1 := by
  simpa only [hs.baseX,hs.baseY,Int.cast_zero,mul_zero,add_zero,Raw.size] using h.1 0

theorem Input.raw.link (hs : s.Valid K) (h : s.raw X) (i : I) :
    X.x i * s.form X.project X.other i = X.size := by
  unfold form Raw.project Raw.other
  rw [← h.base hs]
  linear_combination X.size * (h.1 i)

end
variable {K : Type*} [Field K] {s : Input} {X : Raw K} {z r t a b : K}

def Input.recover (s : Input) (z r t : K) : Raw K :=
  ⟨fun i ↦ t / s.form z r i, 1/t, z/t, r/t⟩

theorem Input.raw.nz (hs : s.Valid K) (h : s.raw X) : X.size ≠ 0 :=
  left_ne_zero_of_mul_eq_one (h.base hs)

theorem Input.raw.reconstruct (hs : s.Valid K) (h : s.raw X) :
    s.recover X.project X.other X.size = X := by
  have ht := h.nz hs
  refine Raw.ext (funext fun i ↦ ?_) ?_ ?_ ?_
  · have hi := h.link hs i
    have hn := right_ne_zero_of_mul (hi ▸ ht : X.x i * s.form X.project X.other i ≠ 0)
    exact (div_eq_iff hn).mpr hi.symm
  · exact (div_eq_iff ht).mpr (by rw [mul_comm,h.base hs])
  · exact (mul_div_cancel_left₀ X.v ht)
  · exact (mul_div_cancel_left₀ X.w ht)

theorem Input.raw.normalize (hs : s.Valid K) (h : s.raw X) :
    ∃ a b : K, s.fits X.project X.other X.size a b := by
  obtain ⟨i,j,hij⟩ := (hs.gale _).mp h.2
  refine ⟨-i/X.size^s.j,-j/X.size^s.j,fun k ↦ ?_⟩
  have ht := h.nz hs
  have h₁ := hij k
  unfold score at h₁
  have h₂ : ((s.h k:K)*X.size - s.l k*s.form X.project X.other k) * X.size^s.j =
      (s.c k*i + s.e k*j) * s.form X.project X.other k ^ (s.j+1) := by
    rw [← h.link hs k,← h₁,mul_pow,pow_succ]
    ring
  simp only [row,Row.holds]
  field_simp
  linear_combination h₂

theorem Input.fits.regular [CharZero K] (hs : s.Valid K) (h : s.fits z r t a b)
    (ht : t ≠ 0) (i : I) : s.form z r i ≠ 0 := by
  intro he
  specialize h i
  simp only [row,Row.holds,he,zero_pow (Nat.succ_ne_zero _),mul_zero,zero_mul,add_zero] at h
  exact mul_ne_zero (Int.cast_ne_zero.mpr (hs.high i)) ht h

theorem Input.fits.solution [CharZero K] (hs : s.Valid K) (h : s.fits z r t a b) (ht : t ≠ 0) :
    s.raw (s.recover z r t) := by
  constructor
  · intro i
    have hi := h.regular hs ht i
    simp only [recover]
    rw [div_mul_eq_mul_div z,div_mul_eq_mul_div r,← add_div,← add_div]
    change t / s.form z r i * (s.form z r i / t) = 1
    field_simp
  apply (hs.gale _).mpr
  refine ⟨-a*t^s.j,-b*t^s.j,fun i ↦ ?_⟩
  have hi := h.regular hs ht i
  specialize h i
  simp only [row,Row.holds] at h
  simp only [score,recover,div_pow]
  field_simp
  linear_combination h

theorem Input.project_recover (hs : s.Valid K) (ht : t ≠ 0) :
    (s.recover z r t).project = z := by
  simp only [Raw.project,Raw.size,recover,form,hs.baseX,hs.baseY,Int.cast_zero,
    mul_zero,add_zero,div_one]
  field_simp

end DegreeInvariants.Eliminant
