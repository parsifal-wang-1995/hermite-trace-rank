module

public import DegreeInvariants.FiberRecovery
public import Mathlib.Data.Finset.Max

/-!
# From unordered fiber sizes to the array of power classes

The input here is an arbitrary multiset of positive natural numbers.
There is no chosen numbering of the fibers, and no prescribed list
of admissible sizes.
-/

@[expose] public section
noncomputable section
namespace DegreeInvariants.FiberPowers
open Finset

def Positive (s : Multiset ℕ) := ∀ i ∈ s, 0 < i

def price (u v : ℕ) (s : Multiset ℕ) := (s.map (weight u v)).sum

def decode (v : ℕ) (S M : Finset ℕ) (x : Counts) : Multiset ℕ :=
  ∑ k ∈ S, ∑ m ∈ M, Multiset.replicate (x k m) (k*m^v)

variable {v n : ℕ} {S M : Finset ℕ} {x y : Counts}

theorem factor (hv : 0 < v) (hn : 0 < n) :
    ∃ k m, Free v k ∧ 0 < m ∧ k*m^v = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : Free v n
    · exact ⟨n,1,h,by decide,by simp⟩
    have h' : ¬∀ m : ℕ, m^v ∣ n → m = 1 := fun g ↦ h ⟨hn,g⟩
    push Not at h'
    obtain ⟨m,⟨z,rfl⟩,hne⟩ := h'
    have hm : 0 < m := by
      by_contra! ht
      simp [Nat.eq_zero_of_le_zero ht,zero_pow hv.ne'] at hn
    have hz : 0 < z := by
      by_contra! ht
      simp [Nat.eq_zero_of_le_zero ht] at hn
    have he : 1 < m^v := lt_of_lt_of_le (by omega) (Nat.le_self_pow hv.ne' m)
    have hl : z < m^v*z := by simpa using Nat.mul_lt_mul_of_pos_right he hz
    obtain ⟨k,b,hf,hb,hk⟩ := ih z hl hz
    refine ⟨k,m*b,hf,Nat.mul_pos hm hb,?_⟩
    rw [mul_pow,← hk]
    ring

theorem free_small (hv : 2 ≤ v) (hn : 0 < n) (hu : n ≤ 2) : Free v n := by
  refine ⟨hn,fun m hd ↦ ?_⟩
  have h := Nat.le_of_dvd hn hd
  have he := Nat.pow_le_pow_right (show 0 < m by
    by_contra! ht
    have hp := Nat.pos_of_dvd_of_pos hd hn
    simp [Nat.eq_zero_of_le_zero ht,zero_pow (by omega : v ≠ 0)] at hp) hv
  have hm := Nat.le_self_pow (by omega : v ≠ 0) m
  have hp : 0 < m := by
    by_contra! ht
    have hn' := Nat.pos_of_dvd_of_pos hd hn
    simp [Nat.eq_zero_of_le_zero ht,zero_pow (by omega : v ≠ 0)] at hn'
  nlinarith

theorem frame_exists (hv : 2 ≤ v) (n : ℕ) :
    ∃ S M, Frame v S M ∧ ∀ i, 0 < i → i ≤ n → ∃ k ∈ S, ∃ m ∈ M, k*m^v = i := by
  classical
  let M := (range (n+4)).filter fun m ↦ 0 < m
  let S := (range (n+4)).filter (Free v)
  refine ⟨S,M,⟨fun _ h ↦ (mem_filter.mp h).2,?_,fun _ h ↦ (mem_filter.mp h).2,?_⟩,?_⟩
  · intro j hj
    simp at hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),free_small hv (by omega) (by omega)⟩
  · intro j hj
    simp at hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
  intro i hi hb
  obtain ⟨k,m,hf,hm,he⟩ := factor (show 0 < v by omega) hi
  have h₁ : k ≤ i := he ▸ Nat.le_mul_of_pos_right k (pow_pos hm v)
  have h₂ : m ≤ i := he ▸ (Nat.le_self_pow (by omega : v ≠ 0) m).trans
    (Nat.le_mul_of_pos_left _ hf.1)
  exact ⟨k,mem_filter.mpr ⟨mem_range.mpr (by omega),hf⟩,m,
    mem_filter.mpr ⟨mem_range.mpr (by omega),hm⟩,he⟩

theorem decode_plus (v : ℕ) (S M : Finset ℕ) (x y : Counts) :
    decode v S M (fun k m ↦ x k m + y k m) = decode v S M x + decode v S M y := by
  simp only [decode,Multiset.replicate_add,sum_add_distrib]

theorem decode_exists (hc : ∀ i, 0 < i → i ≤ n → ∃ k ∈ S, ∃ m ∈ M, k*m^v = i)
    {s : Multiset ℕ} (hs : Positive s) (hb : s.sum ≤ n) :
    ∃ x, decode v S M x = s := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨fun _ _ ↦ 0,by simp [decode]⟩
  | cons i s ih =>
    rw [Multiset.sum_cons] at hb
    obtain ⟨x,hx⟩ := ih (fun j hj ↦ hs j (Multiset.mem_cons.mpr (.inr hj))) (by omega)
    obtain ⟨k,hk,m,hm,h⟩ := hc i (hs _ (by simp)) (by omega)
    let y : Counts := fun a b ↦ if a = k ∧ b = m then 1 else 0
    have he : decode v S M y = {i} := by
      rw [decode,sum_eq_single_of_mem k hk]
      · rw [sum_eq_single_of_mem m hm]
        · simp [y,h]
        intro b _ hne
        simp [y,hne]
      intro a _ hne
      simp [y,hne]
    exact ⟨fun a b ↦ y a b + x a b,by rw [decode_plus,he,hx,Multiset.singleton_add]⟩

theorem decode_equal (v : ℕ) (h : ∀ k ∈ S, ∀ m ∈ M, x k m = y k m) :
    decode v S M x = decode v S M y :=
  sum_congr rfl fun k hk ↦ sum_congr rfl fun m hm ↦ by rw [h k hk m hm]

theorem decode_size (v : ℕ) (S M : Finset ℕ) (x : Counts) :
    (decode v S M x).sum = size v S M x := by
  change Multiset.sumAddMonoidHom (decode v S M x) = _
  rw [decode,map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_sum,row,mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  change (Multiset.replicate _ _).sum = _
  rw [Multiset.sum_replicate,smul_eq_mul]
  ring

theorem decode_price (u v : ℕ) (S M : Finset ℕ) (x : Counts) :
    price u v (decode v S M x) = reading u v S M x := by
  let hom := Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom (weight u v))
  change hom (decode v S M x) = _
  rw [decode,map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  change ((Multiset.replicate _ _).map (weight u v)).sum = _
  rw [Multiset.map_replicate,Multiset.sum_replicate,nsmul_eq_mul]

end DegreeInvariants.FiberPowers
