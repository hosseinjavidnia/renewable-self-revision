import RenewableSelfRevision.TraceWalk.Weights

/-! Weighted portmanteau with both a moving starting margin and a fixed
small cube of starts on the lower side. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Markov Markov.Law MeasureTheory Coefficient Filter Topology
variable (hv : ∀ i, 0 < v i) {T : ℝ} (ht : 0 ≤ T) (x : ι → ℝ)
  (J : Set (ℝ × C(Time T,ι → ℝ)))

theorem upper_lim (hJ : IsClosed J) {r : ℝ} (hr : value v m hv ht J < r) :
    ∀ᶠ B in atTop, windowMass v m B hv ht J (2 * error v B) < r := by
  let δ (b : ℝ) := 2 * error v (b / Real.sqrt (clock v))
  have hs := Real.sqrt_pos.mpr (clock_pos v hv)
  have he : Tendsto δ atTop (𝓝 0) := by
    simpa [δ,Function.comp_def] using
      ((error_tendsto v hv).comp (tendsto_id.atTop_div_const hs)).const_mul 2
  have hh := Upper.weighted_upper (chain v hv) () (increment v) ht (price v m) (lift J)
    (centered v hv) (lift_closed J hJ) he hr
  filter_upwards [(scale_tendsto v hv).eventually hh] with B hB
  have h := hB ()
  rw [show δ (scale v B) = 2 * error v B by simp [δ,scale,hs.ne']] at h
  exact h

theorem lower_lim (hJ : IsOpen J) {r : ℝ} (hr : 0 ≤ r) (hl : r < value v m hv ht J) :
    ∀ᶠ p in 𝓝[>] (0:ℝ) ×ˢ (atTop : Filter ℝ),
      r < windowMass v m p.2 hv ht J (p.1 + p.2⁻¹) := by
  apply eventually_iff_seq_eventually.mpr
  intro b hb
  have hs := (scale_tendsto v hv).comp hb.snd
  have hd : Tendsto (fun n => (b n).1 + (b n).2⁻¹) atTop (𝓝 0) := by
    simpa using (hb.fst.mono_right nhdsWithin_le_nhds).add hb.snd.inv_tendsto_atTop
  have hμ := ((chain v hv).row_invariance () () (increment v) (centered v hv) ht).comp hs
  have hc : LowerSemicontinuous (Upper.weight ht (price v m) (lift J)) := by
    apply open_weight_lowerSemicontinuous (lift_open J hJ)
    · unfold Wiener.terminalWeight; fun_prop
    · exact fun _ => (Real.exp_pos _).le
  have hi : Integrable (fun w => Upper.weight ht (price v m) (lift J) (0,w))
      (Wiener.window (walk v hv) T) := by
    have ha := (lift_open J hJ).measurableSet.preimage
      ((measurable_const (a:=(0:ℝ))).prodMk measurable_id)
    exact (Wiener.terminal_integrable (walk v hv) ht _).indicator ha
  exact moving_weighted_lower hμ hd hc (Upper.weight_nn _ _ _) hi
    (fun _ => (chain v hv).distribution_integrable ..) hr hl

variable {G x} {γ : ℝ} (hg : Joint.Geometry G γ)
include hg

theorem upper_uniform (hx : 0 ≤ x) {r : ℝ} (hr : target v m G hv ht x < r) :
    ∀ᶠ B in atTop, ∀ y, x ≤ y → mass v m G B (horizon T (scale v B)) y < r := by
  rw [← outside_value v m hv ht hg] at hr
  filter_upwards [upper_lim v m hv ht _ (outside_closed ..) hr,eventually_gt_atTop (0:ℝ)]
    with B hB hb
  exact fun _ hy => (mass_upper v m hv ht hg hb hx hy).trans_lt hB

theorem lower_uniform (hx : 0 ≤ x) (hi : Room G x) {r : ℝ} (hr : r < target v m G hv ht x) :
    ∃ d > 0, ∀ᶠ B in atTop, ∀ y, 0 ≤ y → (∀ i, y i ≤ x i + d) →
      r < mass v m G B (horizon T (scale v B)) y := by
  by_cases h : r < 0
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ _ _ => h.trans_le (mass_nn _ _ _ _ hv _ _)⟩
  rw [← inside_value v m hv ht hg hx hi] at hr
  obtain ⟨p,hp,q,hq,hl⟩ := eventually_prod_iff.mp
    (lower_lim v m hv ht _ (inside_open _ _ _ hg.down) (le_of_not_gt h) hr)
  obtain ⟨d,hpd,hd⟩ := (hp.and self_mem_nhdsWithin).exists
  refine ⟨d,hd,?_⟩
  filter_upwards [hq,eventually_gt_atTop (0:ℝ)] with B hB hb
  exact fun _ hy hxy => (hl hpd hB).trans_le (mass_lower v m hv ht hg hb (le_of_lt hd) hy hxy)

theorem converge (hx : 0 ≤ x) (hi : Room G x) :
    Tendsto (fun B => mass v m G B (horizon T (scale v B)) x)
      atTop (𝓝 (target v m G hv ht x)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨d,hd,hh⟩ := lower_uniform v m hv ht hg hx hi hr
    exact hh.mono fun _ h => h _ hx (fun _ => le_add_of_nonneg_right hd.le)
  · exact fun _ hr => (upper_uniform v m hv ht hg hx hr).mono fun _ h => h _ le_rfl





end RenewableSelfRevision.TraceWalk
