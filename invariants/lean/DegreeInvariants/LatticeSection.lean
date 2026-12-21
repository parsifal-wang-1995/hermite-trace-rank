module

public import DegreeInvariants.CosetFibers
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# A section of restriction compatible with every coordinate face

Write the target of characters additively. The vectors vᵢ form a
basis of a finite-index sublattice of M. After clearing a denominator
d, the coordinate functions aᵢ are integer-valued homomorphisms.
The choice of a d-th root in the target need not be additive.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Projected

structure Coordinates (I M : Type) [AddCommGroup M] where
  v : I → M
  a : I → M →+ ℤ
  den : ℕ
  same : ∀ i, a i (v i) = den
  other : ∀ i j, i ≠ j → a i (v j) = 0

namespace Coordinates

variable {I M A : Type} [AddCommGroup M] [AddCommGroup A] (c : Coordinates I M)

def Span (s : Set I) : AddSubgroup M := AddSubgroup.closure (c.v '' s)

/-- Points in the saturation of the indicated coordinate subgroup. -/
def Sat (s : Set I) (m : M) : Prop := ∃ n : ℕ, 0 < n ∧ n • m ∈ c.Span s

theorem no_coordinate {s : Set I} {i : I} (hi : i ∉ s) {m : M} (hm : c.Sat s m) :
    c.a i m = 0 := by
  have hs : c.Span s ≤ (c.a i).ker := by
    apply AddSubgroup.closure_le _ |>.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact AddMonoidHom.mem_ker.mpr (c.other i j (fun e ↦ hi (e ▸ hj)))
  obtain ⟨n,hn,h⟩ := hm
  have hh := AddMonoidHom.mem_ker.mp (hs h)
  rw [map_nsmul,nsmul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast hn.ne')

/-- The character subgroup trivial on the chosen lifts. -/
def torsion (A : Type) [AddCommGroup A] : AddSubgroup (M →+ A) where
  carrier := {f | ∀ i, f (c.v i) = 0}
  zero_mem' _ := rfl
  add_mem' := by
    intro f g hf hg i
    rw [AddMonoidHom.add_apply,hf i,hg i,add_zero]
  neg_mem' := by
    intro f hf i
    rw [AddMonoidHom.neg_apply,hf i,neg_zero]

variable [Fintype I] (root : A → A)

def extend (z : I → A) : M →+ A where
  toFun m := ∑ i, c.a i m • z i
  map_zero' := by simp
  map_add' := by
    intro m n
    simp only [map_add,add_zsmul,Finset.sum_add_distrib]

def lift (z : I → A) := c.extend (root ∘ z)

theorem lift_v (hr : ∀ t, c.den • root t = t) (z : I → A) (i : I) :
    c.lift root z (c.v i) = z i := by
  classical
  change (∑ j, c.a j (c.v i) • root (z j)) = z i
  rw [Finset.sum_eq_single i,c.same,natCast_zsmul,hr]
  · intro j _ hj
    rw [c.other j i hj,zero_zsmul]
  · simp

theorem compatible {s : Set I} {z z' : I → A} (h : ∀ i ∈ s, z i = z' i)
    {m : M} (hm : c.Sat s m) : c.lift root z m = c.lift root z' m := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ s
  · exact congrArg (fun u ↦ c.a i m • root u) (h i hi)
  rw [c.no_coordinate hi hm,zero_zsmul,zero_zsmul]

variable (hr : ∀ t, c.den • root t = t)

def residual (x : M →+ A) : ↥(c.torsion A) :=
  ⟨x - c.lift root (x ∘ c.v),fun i ↦ by rw [AddMonoidHom.sub_apply,c.lift_v root hr]; exact sub_self _⟩

def assemble (u : (I → A) × ↥(c.torsion A)) : M →+ A :=
  u.2.val + c.lift root u.1

def decomposition : (M →+ A) ≃ (I → A) × ↥(c.torsion A) where
  toFun x := (x ∘ c.v,c.residual root hr x)
  invFun := c.assemble root
  left_inv x := sub_add_cancel _ _
  right_inv := by
    rintro ⟨z,r⟩
    have hz : c.assemble root (z,r) ∘ c.v = z := by
      funext i
      change r.val (c.v i) + c.lift root z (c.v i) = z i
      rw [r.property i,c.lift_v root hr,zero_add]
    apply Prod.ext hz
    apply Subtype.ext
    change c.assemble root (z,r) - c.lift root (c.assemble root (z,r) ∘ c.v) = r.val
    rw [hz]
    exact add_sub_cancel_right _ _

def annihilator (A : Type) [AddCommGroup A] (W : Set M) : AddSubgroup ↥(c.torsion A) where
  carrier := {r | ∀ m ∈ W, r.val m = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro f g hf hg m hm
    change f.val m + g.val m = 0
    rw [hf m hm,hg m hm,add_zero]
  neg_mem' := by
    intro f hf m hm
    change -f.val m = 0
    rw [hf m hm,neg_zero]

theorem restrict_iff {s : Set I} {W : Set M} (hs : ∀ m ∈ W, c.Sat s m)
    {x y : M →+ A} (he : ∀ i ∈ s, x (c.v i) = y (c.v i)) :
    (∀ m ∈ W, x m = y m) ↔
      -c.residual root hr x + c.residual root hr y ∈ c.annihilator A W := by
  change _ ↔ ∀ m ∈ W, -(x m - c.lift root (x ∘ c.v) m) +
    (y m - c.lift root (y ∘ c.v) m) = 0
  refine forall_congr' fun m ↦ forall_congr' fun hm ↦ ?_
  rw [c.compatible root (z := x ∘ c.v) (z' := y ∘ c.v) he (hs m hm),neg_add_eq_zero,
    sub_left_inj]

end Coordinates
end DegreeInvariants.Projected
