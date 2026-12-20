import RenewableSelfRevision.Airy.Transfer

/-! Continuum generator comparison including the singular terminal
price. Time goes to infinity at the auxiliary width before that width
returns to the original interval. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open RobinPass Nonlinear Filter Set Topology Real
open scoped NNReal Classical
variable {ℓ z a r : ℝ} {F : Test}

theorem log_limit (hl : 0 ≤ ℓ) (ha : 0 < a) (z : ℝ) :
    Tendsto (fun T => log (prob Leak.D (field ℓ z) (Leak.box a) T)/T) atTop
      (𝓝 (Leak.P ℓ a z - z^2/2)) := by
  have he := loss_limit _ Leak.rank (field_lip hl z)
    (ordered_plus (Leak.drain_lip hl) (Leak.drain_ordered hl) _) (Leak.domain ha)
  rw [Leak.pressure_def hl ha,sub_right_comm,sub_self,zero_sub]
  simpa only [neg_div,neg_neg] using he.neg

theorem width_continuous (hl : 0 ≤ ℓ) (ha : 0 < a) (z : ℝ) :
    ContinuousAt (fun A => Leak.P ℓ A z) a := by
  have he := (Leak.shifted_joint hl ha 0 z).comp (x:=a) (f:=fun A => ((A,0),z))
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
  simpa [Function.comp_def,Leak.shifted] using he

theorem Super.pressure (hf : Super F (drive ℓ z) a r) (hl : 0 ≤ ℓ) (ha : 0 < a) :
    Leak.P ℓ a z - z^2/2 ≤ r := by
  apply le_of_tendsto (((width_continuous hl ha z).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Iio a))).sub_const (z^2/2))
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ha)] with A hA hA'
  obtain ⟨c,hc,he⟩ := hf.fixed hl hA' hA
  refine le_of_tendsto_of_tendsto (log_limit hl hA' z) (constant_limit hc r) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact div_le_div_of_nonneg_right (log_le_log
    (prob_pos _ Leak.rank (field_lip hl z) (Leak.domain hA') ht.le) (he T ht)) ht.le

theorem Sub.pressure (hf : Sub F (drive ℓ z) a r) (hl : 0 ≤ ℓ) (ha : 0 < a) :
    r ≤ Leak.P ℓ a z - z^2/2 := by
  apply ge_of_tendsto (((width_continuous hl ha z).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi a))).sub_const (z^2/2))
  filter_upwards [eventually_mem_nhdsWithin] with A hA
  obtain ⟨c,hc,he⟩ := hf.fixed hl ha hA
  refine le_of_tendsto_of_tendsto (constant_limit hc r) (log_limit hl (ha.trans hA) z) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  exact div_le_div_of_nonneg_right (log_le_log (by positivity) (he T ht)) ht.le

end RenewableSelfRevision.Airy
