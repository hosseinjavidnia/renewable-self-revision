import RenewableSelfRevision.Placement.Words
/- Adapted from RenewableSelfRevision.Triangle.Estimates. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace RenewableSelfRevision.Placement.Line
open Finset
open scoped Classical

theorem full_valid (b : ℕ) : Valid b full := Nat.zero_le _

theorem unit_volume (b n : ℕ) (g : State → ℝ) :
    volume b 1 g full n = ∑ w ∈ live b full n, g (finish full w) := by
  simp [volume]

theorem clean_volume (b n : ℕ) (g : State → ℝ) :
    volume b 0 g full n = ∑ w ∈ clean b n, g (finish full w) := by
  unfold volume clean
  rw [sum_filter]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with h
  · simp [h]
  · simp [zero_pow h]

theorem sum_bounds {b n : ℕ} {S : Finset (List Act)} (sub : S ⊆ live b full n)
    {c C : ℝ} {g : State → ℝ} (hg : ∀ s, Valid b s → c ≤ g s ∧ g s ≤ C) :
    (S.card:ℝ) * c ≤ ∑ w ∈ S, g (finish full w) ∧
    ∑ w ∈ S, g (finish full w) ≤ (S.card:ℝ) * C := by
  have E (w) (h : w ∈ S) := hg _ (terminal_valid ((live_mem ..).mp (sub h)).2)
  constructor
  · simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := S) (f := fun _ => c) (fun w h => (E w h).1)
  · simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := S) (g := fun _ => C) (fun w h => (E w h).2)

theorem live_bounds (b : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
    c * (2 * factorB b)^n ≤ ((live b full n).card:ℝ) ∧
    ((live b full n).card:ℝ) ≤ C * (2 * factorB b)^n := by
  obtain ⟨m,M,hm,hM,bd⟩ := bounds (gB_pos b)
  have hp := gB_pos b full (full_valid b)
  refine ⟨gB b full / M,gB b full / m,by positivity,by positivity,fun n => ?_⟩
  have z := volume_exact (fun _ h => eigenB b h) n full (full_valid b)
  rw [unit_volume] at z
  have h := sum_bounds (n := n) (S := live b full n) (Subset.refl _) bd
  rw [z] at h
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hM,mul_comm (gB b full)]
    exact h.2
  · rw [div_mul_eq_mul_div, le_div_iff₀ hm,mul_comm (gB b full)]
    exact h.1

theorem clean_lower (b : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    c * (2 * factorA b)^n ≤ ((clean b n).card:ℝ) := by
  obtain ⟨m,M,_,hM,bd⟩ := bounds (gA_pos b)
  have hp := gA_pos b full (full_valid b)
  refine ⟨gA b full / M,by positivity, fun n => ?_⟩
  have z := volume_exact (fun _ h => eigenA b h) n full (full_valid b)
  rw [clean_volume] at z
  have h := (sum_bounds (n := n) (S := clean b n) (filter_subset _ _) bd).2
  rw [z] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ hM, mul_comm (gA b full)]
  exact h

theorem band_live (b n : ℕ) (x : ℝ) :
    band b n x ⊆ live b full n := filter_subset _ _

theorem clean_band (b n : ℕ) {x : ℝ} (hx : (b:ℝ) ≤ x) :
    clean b n ⊆ band b n x := by
  intro w hw
  obtain ⟨hw,hz⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨hw,le_trans ?_ hx⟩
  have h := no_loss_window ((live_mem ..).mp hw).2 hz (le_refl b)
  exact_mod_cast h

theorem band_loss {b n : ℕ} {x : ℝ} {w : List Act} (h : w ∈ band b n x) :
    (lost full w:ℝ) ≤ (b:ℝ) + x := by
  obtain ⟨hw, hwin⟩ := mem_filter.mp h
  have t := terminal_valid ((live_mem ..).mp hw).2
  have low := (abs_le.mp hwin).1
  rw [signed_balance full] at low
  have hi : (finish full w:ℝ) ≤ (b:ℝ) := by
    unfold Valid at t
    exact_mod_cast t
  simp only [full,Nat.cast_zero,sub_zero] at low
  push_cast at low
  unfold full at hi ⊢
  linarith

theorem weighted_upper {b : ℕ} (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ), 0 < q → q ≤ 1 → ∀ (n : ℕ) (x : ℝ),
    ((band b n x).card:ℝ) * q ^ ((b:ℝ) + x) ≤
      C * (2 * (factorA b + q/2))^n := by
  obtain ⟨m,M,hm,_,bd⟩ := bounds (gA_pos b)
  have hp := gA_pos b full (full_valid b)
  refine ⟨gA b full / m,by positivity,fun q hq h1 n x => ?_⟩
  have ha := factorA_pos hb
  have z := volume_upper hq.le (by positivity : 0 ≤ factorA b + q/2)
    (fun _ h => spill_bound hq.le h) n full (full_valid b)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm (gA b full), mul_assoc]
  refine le_trans ?_ z
  unfold volume
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (band_live b n x)
    (fun w hw _ => mul_nonneg (pow_nonneg hq.le _) (gA_pos b _ (terminal_valid
      ((live_mem ..).mp hw).2)).le))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun w hw => ?_
  have hq' := Real.rpow_le_rpow_of_exponent_ge hq h1 (band_loss hw)
  rw [Real.rpow_natCast] at hq'
  have hu := terminal_valid ((live_mem ..).mp (band_live b n x hw)).2
  exact mul_le_mul hq' (bd _ hu).1 hm.le (pow_nonneg hq.le _)

end RenewableSelfRevision.Placement.Line
