module

public import DegreeInvariants.GridGaps

/-!
# From inequalities around one corner to inequalities on all rectangles

First extend a transitive relation across an interval. Then do this
twice, keeping a neighborhood in the other variable during the first
pass. No smoothness at the walls is needed.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.Grid
open Filter Topology

def unitRange := Set.Icc (0:ℝ) 1

theorem propagate (R : ℝ → ℝ → Prop) (trans : ∀ a b c, R a b → R b c → R a c)
    (loc : ∀ a ∈ unitRange, ∀ᶠ b in 𝓝 a, b ∈ unitRange → R (min a b) (max a b)) :
    R 0 1 := by
  let X := {a | a ∈ unitRange ∧ R 0 a}
  have h0 : (0:ℝ) ∈ unitRange := ⟨le_rfl,zero_le_one⟩
  have start : (0:ℝ) ∈ X :=
    ⟨h0,by simpa using (loc 0 h0).self_of_nhds h0⟩
  have ne : X.Nonempty := ⟨0,start⟩
  have bound : BddAbove X := ⟨1,fun _ h ↦ h.1.2⟩
  let a := sSup X
  have ha : a ∈ unitRange := ⟨le_csSup bound start,csSup_le ne fun _ h ↦ h.1.2⟩
  have near := loc a ha
  have reachable : R 0 a := by
    obtain ⟨b,hb,h⟩ := ((mem_closure_iff_frequently.mp (csSup_mem_closure ne bound)).and_eventually
      near).exists
    have le : b ≤ a := le_csSup bound hb
    exact trans _ _ _ hb.2 (by simpa only [min_eq_right le,max_eq_left le] using h hb.1)
  rcases ha.2.eq_or_lt with e|lt
  · exact e ▸ reachable
  have after : ∀ᶠ b in 𝓝[>] a, a < b := self_mem_nhdsWithin
  obtain ⟨b,ab,b1,h⟩ := (after.and (((gt_mem_nhds lt).and near).filter_mono
    nhdsWithin_le_nhds)).exists
  have hb : b ∈ unitRange := ⟨ha.1.trans ab.le,b1.le⟩
  have h' : R a b := by simpa only [min_eq_left ab.le,max_eq_right ab.le] using h hb
  exact (ab.not_ge (le_csSup bound (show b ∈ X from ⟨hb,trans _ _ _ reachable h'⟩))).elim

theorem rectangles (P : ℝ → ℝ → ℝ → ℝ → Prop)
    (h1 : ∀ a b c d e, P a b d e → P b c d e → P a c d e)
    (h2 : ∀ a b c d e, P d e a b → P d e b c → P d e a c)
    (loc : ∀ s ∈ unitRange, ∀ t ∈ unitRange, ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t),
      p.1 ∈ unitRange → p.2 ∈ unitRange →
      P (min s p.1) (max s p.1) (min t p.2) (max t p.2)) :
    P 0 1 0 1 := by
  apply propagate (fun t t' ↦ P 0 1 t t') (fun _ _ _ ↦ h2 _ _ _ _ _)
  intro t ht
  let R := fun a b ↦ ∀ᶠ v in 𝓝 t, v ∈ unitRange → P a b (min t v) (max t v)
  refine propagate R ?_ ?_
  · intro a b c hab hbc
    filter_upwards [hab,hbc] with v h h' hv
    exact h1 _ _ _ _ _ (h hv) (h' hv)
  intro s hs
  have h := loc s hs t ht
  rw [nhds_prod_eq] at h
  filter_upwards [h.curry] with u hu hus
  filter_upwards [hu] with v hv hv'
  exact hv hus hv'

theorem rectangles_le (f : ℝ → ℝ → ℝ)
    (loc : ∀ s ∈ unitRange, ∀ t ∈ unitRange, ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t),
      p.1 ∈ unitRange → p.2 ∈ unitRange →
      f (min s p.1) (min t p.2) + f (max s p.1) (max t p.2) ≤
        f (min s p.1) (max t p.2) + f (max s p.1) (min t p.2)) :
    f 0 0 + f 1 1 ≤ f 0 1 + f 1 0 :=
  rectangles (fun a b d e ↦ f a d + f b e ≤ f a e + f b d)
    (by intros; linarith) (by intros; linarith) loc

theorem rectangles_eq (f : ℝ → ℝ → ℝ)
    (loc : ∀ s ∈ unitRange, ∀ t ∈ unitRange, ∀ᶠ p : ℝ × ℝ in 𝓝 (s,t),
      p.1 ∈ unitRange → p.2 ∈ unitRange →
      f (min s p.1) (min t p.2) + f (max s p.1) (max t p.2) =
        f (min s p.1) (max t p.2) + f (max s p.1) (min t p.2)) :
    f 0 0 + f 1 1 = f 0 1 + f 1 0 :=
  rectangles (fun a b d e ↦ f a d + f b e = f a e + f b d)
    (by intros; linarith) (by intros; linarith) loc

end DegreeInvariants.Grid
