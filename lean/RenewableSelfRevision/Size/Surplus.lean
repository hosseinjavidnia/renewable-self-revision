import RenewableSelfRevision.Size.Laplace

noncomputable section
namespace RenewableSelfRevision.Size
open Set Filter Topology Real
open scoped Classical
variable {p : ℕ → ℝ} {κ γ : ℝ} {F : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

structure Surplus (F : ℕ → ℕ → ℝ) (α : ℝ) : Prop extends Service F where
  pos : 0 < α
  mono : ∀ i j n, i ≤ j → F i n ≤ F j n
  uniform : ∀ δ : ℝ, 0 < δ → δ < α → ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop, ∀ n : ℕ,
    C⁻¹ * exp (-exp (-(α-δ)*B)*n) ≤ F B n ∧
    F B n ≤ C * exp (-exp (-(α+δ)*B)*n)

def surplusSize (α : ℝ) (n : ℕ) := log n / α

variable {α : ℝ}

theorem surplus_grows (ha : 0 < α) : Tendsto (surplusSize α) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const ha

theorem surplus_n (ha : 0 < α) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) = exp (α * surplusSize α n) := by
  rw [surplusSize,mul_div_cancel₀ _ ha.ne',exp_log (Nat.cast_pos.mpr hn)]

theorem above_price (ha : 0 < α) (hg : 0 < γ) {x δ : ℝ} (hd : δ < α)
    (hx : α < (α-δ)*x) :
    let b := surplusSize α
    Tendsto (fun n => (exp (-(α-δ)*(pick b x n:ℝ))*n) / b n^γ) atTop (𝓝 0) := by
  have hb := surplus_grows ha
  have ht := (speed_grows hb hg).const_div_atTop 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hp
    exact div_nonneg (mul_nonneg (exp_pos _).le (Nat.cast_nonneg _))
      (rpow_pos_of_pos hp γ).le
  filter_upwards [hb.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ)]
    with n hp hn
  refine div_le_div_of_nonneg_right ?_ (rpow_pos_of_pos hp γ).le
  rw [surplus_n ha hn,←exp_add,exp_le_one_iff]
  have hh := Nat.le_ceil (x*surplusSize α n)
  unfold pick
  linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hd.le),
    mul_lt_mul_of_pos_right hx hp]

theorem below_price (ha : 0 < α) {x δ d : ℝ} (hd : 0 < δ)
    (hx : (α+δ)*x < α) :
    let b := surplusSize α
    ∀ᶠ n in atTop, ∀ B : ℕ, (B:ℝ)/b n ≤ x →
      d*b n^γ ≤ exp (-(α+δ)*B)*n := by
  have hb := surplus_grows ha
  have ht := (tendsto_exp_mul_div_rpow_atTop γ _ (sub_pos.mpr hx)).comp hb
  filter_upwards [hb.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ),
    ht.eventually (eventually_ge_atTop d)] with n hp hn hh B hB
  refine ((le_div_iff₀ (rpow_pos_of_pos hp γ)).mp hh).trans ?_
  rw [surplus_n ha hn,←exp_add,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hB) (add_pos ha hd).le]

variable (h : Formation p κ γ) (hf : Surplus F α)
include h hf

theorem surplus_lower {q : ℝ} (hq : κ < q) :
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
  apply h.lower hf.toService hb hp (inv_pos.mpr hC)
    _ (above_price ha h.shape hδ' hi') (by rwa [add_zero])
  filter_upwards [(pick_grows hb hp).eventually hu] with n hn
  rw [←neg_mul]
  exact (hn n).1


theorem surplus_upper {ε x y d : ℝ} (he : ε < 1) (hx : x < 1) (hy : 0 < y)
    (hs : ∀ z : ℝ, ε ≤ |z-1| → z ≤ x ∨ y ≤ z) (hd : d < κ*y^γ) :
    Upper (outsideMass p F (surplusSize α) ε) (fun n => surplusSize α n ^ γ) d := by
  have ha := hf.pos
  have hb := surplus_grows ha
  have ht := rpow_pos_of_pos hy γ
  have hi : ∀ᶠ δ in 𝓝[>] (0:ℝ), (α+δ)*x < α :=
    eventually_nhdsWithin_of_eventually_nhds
      (((continuous_const.add continuous_id).mul continuous_const).tendsto (0:ℝ)
        |>.eventually_lt_const (by simpa using mul_lt_of_lt_one_right ha hx))
  obtain ⟨δ,hi',hδ,hδ'⟩ := (hi.and (eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds ha)))).exists
  obtain ⟨C,hC,hu⟩ := hf.uniform δ hδ hδ'
  obtain ⟨k,hk,hk'⟩ := exists_between (max_lt h.scale ((div_lt_iff₀ ht).mpr hd))
  obtain ⟨hk0,hk1⟩ := max_lt_iff.mp hk
  refine h.upper hf.toService hf.mono hb he hk' hk0.le hC
    (f:=fun B n => exp (-(α+δ)*B)*n) ?_ ?_
  · filter_upwards [hu] with B hB n
    rw [←neg_mul]
    exact (hB n).2
  filter_upwards [hb.eventually (eventually_gt_atTop 0),
    below_price (γ:=γ) (d:=d) ha hδ hi'] with n hp hn B hB _
  rcases hs _ hB with hl|hr
  · exact (hn B hl).trans (le_add_of_nonneg_left
      (mul_nonneg hk0.le (rpow_nonneg (Nat.cast_nonneg _) _)))
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (exp_pos _).le (Nat.cast_nonneg _))
  have hl := rpow_le_rpow hy.le hr h.shape.le
  rw [div_rpow (Nat.cast_nonneg _) hp.le] at hl
  have hh := (le_div_iff₀ (rpow_pos_of_pos hp γ)).mp hl
  exact (mul_le_mul_of_nonneg_right ((div_lt_iff₀ ht).mp hk1).le
    (rpow_pos_of_pos hp γ).le).trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hh hk0.le)

theorem surplus : Result p F (surplusSize α) γ κ := by
  refine h.conclude hf.toService (surplus_grows hf.pos) h.scale
    (fun _ => surplus_lower h hf) ?_ ?_
  · intro d hd
    have hc : Continuous (fun x : ℝ => κ*x^γ) :=
      continuous_const.mul (continuous_rpow_const h.shape.le)
    have he : ∀ᶠ x in 𝓝[<] (1:ℝ), d < κ*x^γ :=
      eventually_nhdsWithin_of_eventually_nhds ((hc.tendsto 1).eventually_const_lt
        (by simpa using hd))
    obtain ⟨x,hx,hx',hx0⟩ := (he.and (eventually_mem_nhdsWithin.and
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)))).exists
    exact surplus_upper h hf zero_lt_one hx' hx0 (fun z _ => le_total z x) hx
  · intro ε he he'
    have hh := one_lt_rpow (lt_add_of_pos_right (1:ℝ) he) h.shape
    obtain ⟨d,hd,hd'⟩ := exists_between (lt_mul_of_one_lt_right h.scale hh)
    refine ⟨d,hd,surplus_upper h hf he' (sub_lt_self 1 he) (by positivity) ?_ hd'⟩
    intro z hz
    rcases le_abs.mp hz with h'|h'
    · right;linarith
    · left;linarith


end RenewableSelfRevision.Size
