import RenewableSelfRevision.Tenure.Dose
import RenewableSelfRevision.Sparse.Growth
import RenewableSelfRevision.Supply.Thetas

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Real Size Topology Entry Formation.Grip Supply Sparse

variable {β γ R ξ : ℝ} {a f : ℕ → ℝ} {j : ℕ}

theorem order (hf : powerBounds f R j) (hr : 0 < R) :
    (∀ n, 0 < f n) ∧ Tendsto (fun n => log (f n)/(n:ℝ)) atTop (𝓝 (log R)) := by
  obtain ⟨l,u,hl,hu,h⟩ := hf
  have hh (n : ℕ) : l*((1+(n:ℝ))^j * R^n) ≤ f n ∧
      f n ≤ u*((1+(n:ℝ))^j * R^n) := by simpa only [mul_assoc] using h n
  have he := log_offset (x:=fun n : ℕ => (1+(n:ℝ))^j * R^n)
    (Eventually.of_forall fun _ => by positivity) tendsto_natCast_atTop_atTop hl hu
    (Eventually.of_forall hh)
  have ht := he.add ((log_poly_limit one_pos j).add (log_power_limit one_pos hr))
  rw [zero_add,zero_add] at ht
  refine ⟨fun n => lt_of_lt_of_le (by positivity) (h n).1,ht.congr fun n => ?_⟩
  rw [one_mul,one_mul,log_mul (by positivity : (1+(n:ℝ))^j ≠ 0) (pow_pos hr n).ne']
  ring

theorem pattern (ha : paid a β) (hf : powerBounds f R j) (hr : 0 < R)
    (he : 0 < ξ) {D : ℕ → ℝ} (hd : Cost D) :
    Tendsto (fun n => log (a n * f n * ξ^n / D n)/(n:ℝ)) atTop
      (𝓝 (log R - β + log ξ)) := by
  obtain ⟨hp,ht⟩ := price_time ha
  obtain ⟨hf',hu⟩ := order hf hr
  have hw := (((hu.sub ht).add (log_power_limit one_pos he)).sub hd.negligible)
  rw [sub_zero] at hw
  refine hw.congr' ?_
  filter_upwards [hp,hd.positive] with n hn hn'
  rw [one_mul,log_div (mul_pos (mul_pos hn (hf' n)) (pow_pos he n)).ne' hn'.ne',
    log_mul (mul_pos hn (hf' n)).ne' (pow_pos he n).ne',log_mul hn.ne' (hf' n).ne']
  ring

theorem discount {L : ℝ} (hr : 0 < R) (hl : R < L) (hb : 0 ≤ β) (d k : ℕ) :
    0 < log (L/R)/(d+2+k) ∧ ∀ γ : ℝ, γ < log (L/R)/(d+2+k) →
      2*γ+d*γ+k*γ-β < log (L/R) := by
  have he := log_pos ((one_lt_div hr).mpr hl)
  refine ⟨by positivity,fun γ hg => ?_⟩
  linarith [(lt_div_iff₀ (by positivity : 0 < (d:ℝ)+2+k)).mp hg]

/-- Two sites, first required, second selects the higher continuing factor.
The hit probability of each site is one half raised to n+1. -/
def site (n : ℕ) := (1/2:ℝ)^(n+1)
def competing (n : ℕ) := site n * (1-site n) * (3/5)^n + site n^2 * (4/5)^n

theorem collapsed : powerBounds competing (3/10) 0 ∧
    Tendsto (fun n => competing n / (site n * (4/5)^n)) atTop (𝓝 0) := by
  have he (n : ℕ) : competing n = (1-site n)/2 * (3/10)^n + 1/4 * (1/5)^n := by
    rw [competing,site,pow_succ,show (3/10:ℝ) = 1/2 * (3/5) by norm_num,
      show (1/5:ℝ) = (1/2)^2 * (4/5) by norm_num,mul_pow,mul_pow,mul_pow,←pow_mul,
      mul_comm n 2,pow_mul]
    ring
  have hs (n : ℕ) : 1/4 * (3/10:ℝ)^n ≤ competing n ∧ competing n ≤ 3/4 * (3/10:ℝ)^n := by
    have hu : site n ≤ 1/2 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have h' : 0 ≤ site n := by unfold site;positivity
    have hc : (1/5:ℝ)^n ≤ (3/10:ℝ)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [he]
    constructor <;> nlinarith [show 0 ≤ (1/5:ℝ)^n by positivity]
  refine ⟨⟨1/4,3/4,by norm_num,by norm_num,fun n => by simpa using hs n⟩,?_⟩
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 3/4 by norm_num) (by norm_num)).const_mul (3/2)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro n
    exact div_nonneg (le_trans (by positivity) (hs n).1) (by unfold site;positivity)
  intro n
  rw [div_le_iff₀ (by unfold site;positivity)]
  apply (hs n).2.trans_eq
  rw [site,pow_succ,show (3/10:ℝ) = (3/4)*(1/2)*(4/5) by norm_num,mul_pow,mul_pow]
  ring

end RenewableSelfRevision.Tenure
