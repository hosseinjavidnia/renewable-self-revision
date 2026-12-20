import RenewableSelfRevision.Size.Profile

noncomputable section
namespace RenewableSelfRevision.Size
open Set Filter Topology Real
open scoped Classical
variable {p : ℕ → ℝ} {κ γ : ℝ} {F : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

structure Critical (F : ℕ → ℕ → ℝ) (χ : ℝ) : Prop extends Service F where
  pos : 0 < χ
  mono : ∀ i j n, i ≤ j → F i n ≤ F j n
  uniform : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ B : ℕ in atTop, ∀ n : ℕ,
    C⁻¹ * exp (-((χ+δ)/(B:ℝ)^2)*n) ≤ F B n ∧
    F B n ≤ C * exp (-((χ-δ)/(B:ℝ)^2)*n)

variable {χ : ℝ} (h : Formation p κ γ) (hf : Critical F χ)

include h hf

theorem critical_lower {q : ℝ} (hq : (1+γ/2)*κ < q) :
    Lower (mix p F) (fun n => criticalSize κ γ χ n ^ γ) q := by
  have hc : Continuous (fun t : ℝ => κ+t*κ*(γ/2)) := by fun_prop
  have he : ∀ᶠ t in 𝓝[>] (1:ℝ), κ+t*κ*(γ/2) < q :=
    eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto 1).eventually_lt_const
      (by linarith))
  obtain ⟨t,ht,ht'⟩ := (he.and eventually_mem_nhdsWithin).exists
  have hp := hf.pos
  have hb := critical_grows h.scale h.shape hp
  obtain ⟨C,hC,hu⟩ := hf.uniform (t*χ-χ) (sub_pos.mpr
    (lt_mul_of_one_lt_left hp ht'))
  apply h.lower hf.toService hb zero_lt_one (inv_pos.mpr (zero_lt_one.trans_le hC))
    _ (scaled_limit h.scale h.shape hp t) (by rwa [Real.one_rpow,mul_one])
  filter_upwards [(pick_grows hb zero_lt_one).eventually hu] with n hn
  rw [←neg_mul,show t*χ=χ+(t*χ-χ) by ring]
  exact (hn n).1

theorem critical_upper {ε r d : ℝ} (he : ε < 1) (hr : 0 < r)
    (hmin : ∀ x : ℝ, 0 < x → ε ≤ |x-1| → r ≤ x^γ+γ/(2*x^2)) (hd : d < r*κ) :
    Upper (outsideMass p F (criticalSize κ γ χ) ε)
      (fun n => criticalSize κ γ χ n ^ γ) d := by
  have hk := h.scale
  have hg := h.shape
  have hx := hf.pos
  have ht := (div_lt_one (mul_pos hr hk)).mpr hd
  obtain ⟨t,ht',ht''⟩ := exists_between (max_lt zero_lt_one ht)
  obtain ⟨ht,hd'⟩ := max_lt_iff.mp ht'
  obtain ⟨C,hC,hu⟩ := hf.uniform (χ-t*χ) (sub_pos.mpr (mul_lt_of_lt_one_left hx ht''))
  have hb := critical_grows hk hg hx
  refine h.upper hf.toService hf.mono hb he (mul_lt_of_lt_one_left hk ht'')
    (mul_pos ht hk).le (zero_lt_one.trans_le hC)
    (f:=fun B n => t*χ/(B:ℝ)^2*n) ?_ ?_
  · filter_upwards [hu] with B hB n
    rw [←neg_mul,show t*χ=χ-(χ-t*χ) by ring]
    exact (hB n).2
  filter_upwards [eventually_gt_atTop (0:ℕ),hb.eventually (eventually_gt_atTop 0)]
    with n hn hp B hB hB'
  have hu' := mul_le_mul_of_nonneg_left (hmin _ (div_pos (Nat.cast_pos.mpr hB') hp) hB)
    (mul_pos ht hk).le
  rw [←scaled_total hk hg hx hn (Nat.cast_pos.mpr hB') t] at hu'
  apply (le_div_iff₀ (rpow_pos_of_pos hp γ)).mp
  exact le_trans (by linarith [(div_lt_iff₀ (mul_pos hr hk)).mp hd']) hu'

theorem critical : Result p F (criticalSize κ γ χ) γ ((1+γ/2)*κ) := by
  have hg := h.shape
  have hk := h.scale
  have hn : 0 < 1+γ/2 := by positivity
  refine h.conclude hf.toService (critical_grows hk hg hf.pos)
    (mul_pos hn hk) (fun _ => critical_lower h hf)
    (fun _ => critical_upper h hf zero_lt_one hn (fun _ hx _ => profile_min hg hx)) ?_
  intro ε he he'
  obtain ⟨r,hr,hr'⟩ := profile_gap hg he he'
  obtain ⟨d,hd,hd'⟩ := exists_between (mul_lt_mul_of_pos_right hr hk)
  exact ⟨d,hd,critical_upper h hf he' (hn.trans hr) hr' hd'⟩

end RenewableSelfRevision.Size

