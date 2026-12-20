import RenewableSelfRevision.HistoricalFormation.Recovery

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation.Family
open Real Filter Topology Finset

def attempts (a b s : ℝ) := (1-a+a*(1-b)*s)/(1-a*b*s)

variable {a b s x : ℝ}

theorem attemptLaw (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1) (hx : x ≤ 1)
    {A D : ℝ} (hA : A = 1-a+a*x*D) (hD : D=1-b+b*A) :
    A = attempts a b x := by
  have hh : a*b < 1 := (mul_lt_of_lt_one_right ha.1 hb.2).trans ha.2
  have he : a*b*x < 1 := (mul_le_of_le_one_right (mul_pos ha.1 hb.1).le hx).trans_lt hh
  rw [attempts,eq_div_iff (by linarith : 1-a*b*x ≠ 0)]
  rw [hD] at hA
  linarith

theorem meanFormula {β g d : ℝ} (hβ : 0 < β) (hg : 0 < g) (hd : 0 < d) (s : ℝ) :
    let a := β/(β+d)
    let b := g/(g+d)
    a*s/(1-a*b) = s*β*(g+d)/(d*(β+g+d)) := by
  dsimp
  have hh : 1 - β/(β+d)*(g/(g+d)) = d*(β+g+d)/((β+d)*(g+d)) := by
    field_simp
    ring
  rw [hh]
  field_simp

theorem next (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hs : 0 < s) (hx : 0 < x) :
    0 < 1-attempts a b (1-s+s*(1-x)) ∧
    (1-attempts a b (1-s+s*(1-x)))⁻¹ = (1-a*b)/(a*s)*x⁻¹ + b := by
  have hh : a*b < 1 := (mul_lt_of_lt_one_right ha.1 hb.2).trans ha.2
  have hd : 0 < 1-a*b*(1-s+s*(1-x)) := by
    linarith [mul_pos (mul_pos ha.1 hb.1) (mul_pos hs hx)]
  have he : 1-attempts a b (1-s+s*(1-x)) = a*s*x/(1-a*b*(1-s+s*(1-x))) := by
    rw [attempts]
    field_simp
    ring
  rw [he]
  refine ⟨div_pos (mul_pos (mul_pos ha.1 hs) hx) hd,?_⟩
  have hp := ha.1
  field_simp
  ring

theorem generation (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hs : 0 < s) {u : ℕ → ℝ} (h0 : u 0 = 1)
    (hu : ∀ i, u (i+1) = 1-attempts a b (1-s+s*(1-u i))) (i : ℕ) :
    let r := (1-a*b)/(a*s)
    0 < u i ∧ (u i)⁻¹ = r^i + b * ∑ j ∈ range i, r^j := by
  dsimp
  induction i with
  | zero => simp [h0]
  | succ i ih =>
    rw [hu]
    obtain ⟨hp,he⟩ := next ha hb hs ih.1
    refine ⟨hp,?_⟩
    rw [he,ih.2,sum_range_succ']
    simp only [pow_zero,pow_succ',← Finset.mul_sum]
    ring

theorem limit (ha : a ∈ Set.Ioo (0:ℝ) 1) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (hs : 0 < s) {u : ℕ → ℝ} (h0 : u 0 = 1)
    (hu : ∀ i, u (i+1) = 1-attempts a b (1-s+s*(1-u i))) :
    Tendsto u atTop (𝓝 (max 0 ((a*s+a*b-1)/(a*b*s)))) := by
  let r := (1-a*b)/(a*s)
  have hh : a*b < 1 := (mul_lt_of_lt_one_right ha.1 hb.2).trans ha.2
  have hr : 0 < r := div_pos (by linarith) (mul_pos ha.1 hs)
  have hp := ha.1
  have hq := hb.1
  have h (n : ℕ) : u n = (r^n + b*∑ j ∈ range n, r^j)⁻¹ :=
    by rw [← (generation ha hb hs h0 hu n).2, inv_inv]
  rcases lt_or_ge r 1 with hl|hl
  · have hx := (div_lt_iff₀ (mul_pos hp hs)).mp hl
    have hc : 0 < a*s+a*b-1 := by linarith
    rw [max_eq_right (div_nonneg hc.le (by positivity))]
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hl).add
      ((hasSum_geometric_of_lt_one hr.le hl).tendsto_sum_nat.const_mul b)
    rw [zero_add] at ht
    have hm := ht.inv₀ (mul_pos hq (inv_pos.mpr (sub_pos.mpr hl))).ne'
    rw [show (b*(1-r)⁻¹)⁻¹ = (a*s+a*b-1)/(a*b*s) by
      rw [mul_inv,inv_inv]; unfold r; field_simp; ring] at hm
    exact hm.congr (fun n => (h n).symm)
  have hx := (le_div_iff₀ (mul_pos hp hs)).mp hl
  have hc : a*s+a*b-1 ≤ 0 := by linarith
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hc (by positivity))]
  have ht : Tendsto (fun n : ℕ => r^n + b*∑ j ∈ range n, r^j) atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.const_mul_atTop hq)
    intro n
    have he : (n:ℝ) ≤ ∑ j ∈ range n, r^j := by
      simpa using sum_le_sum (s := range n) (fun j _ => one_le_pow₀ (n := j) hl)
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left he hq.le)
  exact ht.inv_tendsto_atTop.congr (fun n => (h n).symm)

end RenewableSelfRevision.HistoricalFormation.Family
