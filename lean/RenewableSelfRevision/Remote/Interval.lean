import RenewableSelfRevision.Remote.Window

noncomputable section
namespace RenewableSelfRevision.Remote.Killed
open Markov Markov.Law RobinPass Real Set Filter Topology MeasureTheory
open scoped Classical

variable {x d ε σ T c : ℝ} {P : ℝ → ℝ}

theorem exponential (c : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun T : ℝ => -log (a * exp (-c*T))/T) atTop (𝓝 c) := by
  have ht := ((tendsto_id : Tendsto id (atTop : Filter ℝ) atTop).const_div_atTop (log a)).const_sub c
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [log_mul ha.ne' (exp_pos _).ne',log_exp]
  simp only [id_eq]
  field_simp
  ring

def circumscribe (d ε : ℝ) := wider (wider d ε) ε

theorem squeeze (hd : 0 < d) (σ : ℝ)
    (lo : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ b : ℝ, 0 < b ∧ ∀ T : ℝ, 0 < T →
      b * exp (-(cost σ (d-2*ε))*T) ≤ P T)
    (hi : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ b : ℝ, 0 < b ∧ ∀ T : ℝ, 0 < T →
      P T ≤ b * exp (-(cost σ (circumscribe d ε))*T)) :
    Tendsto (fun T => -log (P T)/T) atTop (𝓝 (cost σ d)) := by
  have hp (T : ℝ) (ht : 0 < T) : 0 < P T := by
    obtain ⟨_,_,hb,h⟩ := lo.exists
    exact (mul_pos hb (exp_pos _)).trans_le (h _ ht)
  rw [tendsto_order]
  constructor
  · intro a ha
    have hc : ContinuousAt (fun ε => cost σ (circumscribe d ε)) 0 := by
      unfold cost circumscribe wider
      fun_prop (disch := simp; positivity)
    have ht : Tendsto (fun ε => cost σ (circumscribe d ε)) (𝓝[>] 0) (𝓝 (cost σ d)) := by
      simpa only [circumscribe,wider,mul_zero,add_zero] using
        (hc.continuousWithinAt (s:=Ioi 0)).tendsto
    obtain ⟨ε,he,b,hb,h⟩ := ((ht.eventually_const_lt ha).and hi).exists
    filter_upwards [(exponential _ hb).eventually_const_lt he,eventually_gt_atTop (0:ℝ)]
      with T hT ht'
    exact hT.trans_le (div_le_div_of_nonneg_right
      (neg_le_neg (log_le_log (hp T ht') (h _ ht'))) ht'.le)
  intro a ha
  have hc : ContinuousAt (fun ε => cost σ (d-2*ε)) 0 := by
    unfold cost
    fun_prop (disch := simp; positivity)
  have ht : Tendsto (fun ε => cost σ (d-2*ε)) (𝓝[>] 0) (𝓝 (cost σ d)) := by
    simpa only [mul_zero,sub_zero] using (hc.continuousWithinAt (s:=Ioi 0)).tendsto
  obtain ⟨ε,he,b,hb,h⟩ := ((ht.eventually_lt_const ha).and lo).exists
  filter_upwards [(exponential _ hb).eventually_lt_const he,eventually_gt_atTop (0:ℝ)]
    with T hT ht'
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (neg_le_neg (log_le_log (mul_pos hb (exp_pos _)) (h _ ht'))) ht'.le) hT

theorem interval_rate (hs : 0 < σ) (hx : x ∈ Ioo 0 d)
    (inside : ∀ T : ℝ, 0 < T → (Wiener.window L T).real (interiorBox σ x d T) ≤ P T)
    (outside : ∀ T : ℝ, 0 < T → P T ≤ (Wiener.window L T).real (box σ x d T)) :
    Tendsto (fun T => -log (P T)/T) atTop (𝓝 (cost σ d)) := by
  have hd := hx.1.trans hx.2
  apply squeeze hd
  · filter_upwards [Ioo_mem_nhdsGT hx.1,Ioo_mem_nhdsGT (sub_pos.mpr hx.2)] with ε he he'
    have hm : x-ε ∈ Ioo 0 (d-2*ε) := ⟨by linarith [he.2],by linarith [he'.2]⟩
    refine ⟨_,phi_positive hm,fun T ht =>
      (closed_mass hs (hm.1.trans hm.2) ht (Ioo_subset_Icc_self hm)).trans
        ((measureReal_mono ?_).trans (inside _ ht))⟩
    intro w hw t
    exact ⟨by linarith [(hw t).1,he.1],by linarith [(hw t).2,he.1]⟩
  filter_upwards [Ioo_mem_nhdsGT hd] with ε he
  have hp := he.1
  obtain ⟨C,hC,h⟩ := open_mass hs (d:=wider d ε) (by unfold wider; positivity) hp
  refine ⟨C,hC,fun T ht => (outside T ht).trans ((measureReal_mono ?_).trans
    (h T ht (x+ε) ⟨by linarith [hx.1],by unfold wider; linarith [hx.2]⟩))⟩
  intro w hw t
  exact ⟨by linarith [(hw t).1],by unfold wider; linarith [(hw t).2]⟩

theorem two_sided (hs : 0 < σ) (hx : x ∈ Ioo 0 d) :
    Tendsto (fun T => -log ((Wiener.window L T).real (interiorBox σ x d T))/T)
      atTop (𝓝 (σ^2*π^2/(2*d^2))) ∧
    Tendsto (fun T => -log ((Wiener.window L T).real (box σ x d T))/T)
      atTop (𝓝 (σ^2*π^2/(2*d^2))) := by
  have hh (T : ℝ) (_ : 0 < T) : (Wiener.window L T).real (interiorBox σ x d T) ≤
      (Wiener.window L T).real (box σ x d T) :=
    measureReal_mono (fun _ hw t => Ioo_subset_Icc_self (hw t))
  exact ⟨interval_rate hs hx (fun _ _ => le_rfl) hh,
    interval_rate hs hx hh (fun _ _ => le_rfl)⟩

end RenewableSelfRevision.Remote.Killed
