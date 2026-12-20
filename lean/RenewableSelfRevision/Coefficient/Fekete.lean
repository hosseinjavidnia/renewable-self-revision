import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Continuous-time Fekete lemma with affine lower control

Subadditivity promotes a lower estimate for times above one to a uniform linear
estimate even near zero. The upper estimate controls the single final remainder.
-/

namespace RenewableSelfRevision.Coefficient
open Filter Set Topology

variable {f : ℝ → ℝ} {A C : ℝ}

theorem subadd_mul_nat
    (hm : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s+t) ≤ f s + f t)
    (hu : ∀ s, 0 ≤ s → f s ≤ C*s) {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    f (n*s) ≤ n*f s := by
  induction n with
  | zero => simpa using hu 0 le_rfl
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_mul, one_mul]
    exact (hm _ _ (mul_nonneg (Nat.cast_nonneg n) hs) hs).trans (add_le_add_right ih _)

theorem subadd_lower
    (hm : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s+t) ≤ f s + f t)
    (hu : ∀ s, 0 ≤ s → f s ≤ C*s)
    (hl : ∀ s, 1 ≤ s → -A*s ≤ f s) {s : ℝ} (hs : 0 < s) : -A ≤ f s / s := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / s)
  have he := (div_lt_iff₀ hs).mp hn
  have hn₀ : 0 < (n : ℝ) := (div_pos one_pos hs).trans hn
  apply (le_div_iff₀ hs).mpr
  apply le_of_mul_le_mul_left _ hn₀
  rw [mul_left_comm]
  exact (hl _ he.le).trans (subadd_mul_nat hm hu hs.le n)

theorem subadd_remainder
    (hm : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s+t) ≤ f s + f t)
    (hu : ∀ s, 0 ≤ s → f s ≤ C*s) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    f t ≤ (f s / s) * t + (C - f s / s) * s := by
  let n := ⌊t/s⌋₊
  let r := t - n*s
  have h1 : (n : ℝ)*s ≤ t :=
    (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg ht hs.le))
  have h2 : t < (n+1 : ℝ)*s := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one (t/s))
  have hr : 0 ≤ r := sub_nonneg.mpr h1
  have hrs : r ≤ s := by unfold r; linarith
  have hC : f s / s ≤ C := (div_le_iff₀ hs).mpr (hu _ hs.le)
  calc
    _ = f (n*s + r) := by rw [show (n:ℝ)*s + r = t by unfold r; ring]
    _ ≤ f (n*s) + f r := hm _ _ (mul_nonneg (Nat.cast_nonneg n) hs.le) hr
    _ ≤ n*f s + C*r := add_le_add (subadd_mul_nat hm hu hs.le n) (hu _ hr)
    _ = f s / s * t + (C - f s / s)*r := by unfold r; field_simp; ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hrs (sub_nonneg.mpr hC)) _

theorem subadd_tendsto
    (hm : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s+t) ≤ f s + f t)
    (hu : ∀ s, 0 ≤ s → f s ≤ C*s)
    (hl : ∀ s, 1 ≤ s → -A*s ≤ f s) :
    Tendsto (fun t => f t / t) atTop (𝓝 (⨅ s : Ioi (0 : ℝ), f s.val / s.val)) := by
  let g (s : Ioi (0 : ℝ)) := f s.val / s.val
  have hb : BddBelow (range g) := by
    refine ⟨-A, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact subadd_lower hm hu hl s.property
  letI : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1,show (0:ℝ) < 1 from one_pos⟩⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact ha.trans_le (ciInf_le hb ⟨t,ht⟩)
  · intro b h
    obtain ⟨⟨s,hs⟩, hsb⟩ := exists_lt_of_ciInf_lt h
    change f s / s < b at hsb
    have hg : 0 < b - f s / s := sub_pos.mpr hsb
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      eventually_gt_atTop ((C - f s / s)*s / (b - f s / s))] with t ht h₀
    apply (div_lt_iff₀ ht).mpr
    apply (subadd_remainder hm hu hs ht.le).trans_lt
    linarith only [(div_lt_iff₀ hg).mp h₀]

end RenewableSelfRevision.Coefficient

