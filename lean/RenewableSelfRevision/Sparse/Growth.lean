import RenewableSelfRevision.Sparse.Polynomial
import RenewableSelfRevision.Sparse.Lower

noncomputable section
namespace RenewableSelfRevision.Sparse
open Finset Matrix Relation Filter Real
open scoped Classical Topology
variable {S : Type*} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {u : S → ℝ}
  {R B C : ℝ}

theorem log_power_limit (hb : 0 < B) (hr : 0 < R) :
    Tendsto (fun n : ℕ => log (B * R ^ n) / n) atTop (𝓝 (log R)) := by
  have ht := (tendsto_const_div_atTop_nhds_zero_nat (log B)).add
    (tendsto_const_nhds (x:=log R))
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [log_mul hb.ne' (pow_pos hr n).ne',log_pow]
  have h : (0:ℝ) < n := by exact_mod_cast hn
  field_simp

theorem log_poly_limit (hc : 0 < C) (m : ℕ) :
    Tendsto (fun n : ℕ => log ((1+C*n)^m) / n) atTop (𝓝 0) := by
  have ha : Tendsto (fun n : ℕ => 1+C*n) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => C*n) (fun _ => le_add_of_nonneg_left one_pos.le)
      (Tendsto.const_mul_atTop hc tendsto_natCast_atTop_atTop)
  have ht := ((tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp ha).const_mul
    ((m:ℝ) * C)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply,pow_one,log_pow,one_mul,show (1+C*n : ℝ)+ -1 = C*n by ring]
  have h : (0:ℝ) < n := by exact_mod_cast hn
  field_simp

theorem log_squeeze {s : ℕ → ℝ} {b : ℝ} {m : ℕ}
    (hr : 0 < R) (hl : 0 < b) (hb : 0 < B) (hc : 0 < C)
    (lo : ∀ n : ℕ, b * R ^ n ≤ s n) (hi : ∀ n : ℕ, s n ≤ B * R ^ n * (1+C*n)^m) :
    Tendsto (fun n : ℕ => log (s n) / n) atTop (𝓝 (log R)) := by
  have h := (log_power_limit hb hr).add (log_poly_limit hc m)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (log_power_limit hl hr) h
    (fun n => div_le_div_of_nonneg_right (log_le_log (by positivity) (lo _)) (by positivity))
    (fun n => ?_)
  rw [←add_div,←log_mul (by positivity) (by positivity)]
  exact div_le_div_of_nonneg_right (log_le_log ((mul_pos hl (pow_pos hr _)).trans_le (lo _))
    (hi _)) (by positivity)

theorem survives (nn : NN K) (hu : 0 ≤ u) (hp : 0 < peak K u) (n : ℕ) :
    0 < survival K u n := by
  obtain ⟨_,hc,h⟩ := exponential_lower nn hu hp
  exact (mul_pos hc (pow_pos hp _)).trans_le (h _)

theorem growth (nn : NN K) (hu : 0 ≤ u) (hp : 0 < peak K u) :
    Tendsto (fun n : ℕ => log (survival K u n) / n) atTop (𝓝 (log (peak K u))) := by
  obtain ⟨_,hc,h⟩ := exponential_lower nn hu hp
  obtain ⟨_,_,hb,hc',h'⟩ := polynomial_upper nn hu hp
  exact log_squeeze hp hc hb hc' h h'

end RenewableSelfRevision.Sparse
