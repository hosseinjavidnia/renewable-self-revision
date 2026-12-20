import RenewableSelfRevision.Ensemble.Span

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Size
noncomputable section
namespace RenewableSelfRevision.Ensemble.Profiles

variable {F G U : ℕ → ℕ → ℝ} {p : ℕ → ℝ} {κ γ χ α : ℝ}

theorem sublinear (hk : 0 < κ) (hg : 0 < γ) (hx : 0 < χ) :
    Tendsto (fun n => criticalSize κ γ χ n/(n:ℝ)) atTop (𝓝 0) := by
  let v := criticalSize κ γ χ
  have hh := critical_grows hk hg hx
  have hw := speed_grows hh hg
  have hc := (hw.atTop_mul_atTop₀ hh).const_div_atTop (2*χ/(γ*κ))
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hh.eventually (eventually_gt_atTop 0)] with n hn hp
  have ht := critical_balance hk hg hx hn
  have ht' := (eq_div_iff (mul_pos hg hk).ne').mp ht
  have he := rpow_pos_of_pos hp γ
  change _/(_*_)=_
  field_simp
  linarith

theorem slow (α : ℝ) : Tendsto (fun n => surplusSize α n/(n:ℝ)) atTop (𝓝 0) := by
  have hh := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := hh.div_const α
  rw [zero_div] at he
  exact he.congr fun n => by simp [surplusSize,div_right_comm]

variable (H : Span F G U) (h : Formation p κ γ)

include H h

/- Use the cutoffs of Size.Critical and Size.Surplus. Only the lower
computations are changed to pay the primer overhead and allow finite
k times the tested capacity of reuse. -/
theorem Span.c_lower (hf : Critical G χ) (hu' : Critical U χ) {q : ℝ} (hq : (1+γ/2)*κ < q) :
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
  apply H.lower h hu'.toService hb (sublinear h.scale h.shape hp) zero_lt_one (inv_pos.mpr (zero_lt_one.trans_le hC))
    _ (scaled_limit h.scale h.shape hp t) (by rwa [Real.one_rpow,mul_one])
  filter_upwards [(pick_grows hb zero_lt_one).eventually hu] with n hn
  rw [←neg_mul,show t*χ=χ+(t*χ-χ) by ring]
  exact (hn n).1

theorem Span.critical (hl : Critical G χ) (hf : Critical U χ) : Size.Result p F (criticalSize κ γ χ) γ ((1+γ/2)*κ) := by
  have hg := h.shape
  have hk := h.scale
  have hn : 0 < 1+γ/2 := by positivity
  refine h.conclude (H.service hf.toService) (critical_grows hk hg hf.pos)
    (mul_pos hn hk) (fun _ => H.c_lower h hl hf)
    (fun _ hd => H.upper h hf.toService (Size.critical_upper h hf zero_lt_one hn (fun _ hx _ => profile_min hg hx) hd)) ?_
  intro ε he he'
  obtain ⟨r,hr,hr'⟩ := profile_gap hg he he'
  obtain ⟨d,hd,hd'⟩ := exists_between (mul_lt_mul_of_pos_right hr hk)
  exact ⟨d,hd,H.upper h hf.toService (Size.critical_upper h hf he' (hn.trans hr) hr' hd')⟩

theorem Span.s_lower (hf : Surplus G α) (hu' : Surplus U α) {q : ℝ} (hq : κ < q) :
    Lower (mix p F) (fun n => surplusSize α n ^ γ) q := by
  have hc : Continuous (fun x : ℝ => κ*x^γ) :=
    continuous_const.mul (continuous_rpow_const h.shape.le)
  have he : ∀ᶠ x in 𝓝[>] (1:ℝ), κ*x^γ < q :=
    eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto 1).eventually_lt_const
      (by simpa using hq))
  obtain ⟨x,hx,hx'⟩ := (he.and eventually_mem_nhdsWithin).exists
  have ha := hf.pos
  have hb := surplus_grows ha
  have ht : 1 < x := hx'
  have hp := zero_lt_one.trans ht
  have hi : ∀ᶠ δ in 𝓝[>] (0:ℝ), α < (α-δ)*x :=
    eventually_nhdsWithin_of_eventually_nhds
      (((continuous_const.sub continuous_id).mul continuous_const).tendsto (0:ℝ)
        |>.eventually_const_lt (by simpa using lt_mul_of_one_lt_right ha ht))
  obtain ⟨δ,hi',hδ,hδ'⟩ := (hi.and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)))).exists
  obtain ⟨C,hC,hu⟩ := hf.uniform δ hδ hδ'
  apply H.lower h hu'.toService hb (slow α) hp (inv_pos.mpr hC)
    _ (above_price ha h.shape hδ' hi') (by rwa [add_zero])
  filter_upwards [(pick_grows hb hp).eventually hu] with n hn
  rw [←neg_mul]
  exact (hn n).1


theorem Span.surplus (hl : Surplus G α) (hf : Surplus U α) : Size.Result p F (surplusSize α) γ κ := by
  refine h.conclude (H.service hf.toService) (surplus_grows hf.pos) h.scale
    (fun _ => H.s_lower h hl hf) ?_ ?_
  · intro d hd
    have hc : Continuous (fun x : ℝ => κ*x^γ) :=
      continuous_const.mul (continuous_rpow_const h.shape.le)
    have he : ∀ᶠ x in 𝓝[<] (1:ℝ), d < κ*x^γ :=
      eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto 1).eventually_const_lt
        (by simpa using hd))
    obtain ⟨x,hx,hx',hx0⟩ := (he.and (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)))).exists
    apply H.upper h hf.toService
    exact surplus_upper h hf zero_lt_one hx' hx0 (fun z _ => le_total z x) hx
  · intro ε he he'
    have hh := one_lt_rpow (lt_add_of_pos_right (1:ℝ) he) h.shape
    obtain ⟨d,hd,hd'⟩ := exists_between (lt_mul_of_one_lt_right h.scale hh)
    refine ⟨d,hd,H.upper h hf.toService (surplus_upper h hf he' (sub_lt_self 1 he) (by positivity) ?_ hd')⟩
    intro z hz
    rcases le_abs.mp hz with h'|h'
    · right;linarith
    · left;linarith


end RenewableSelfRevision.Ensemble.Profiles
