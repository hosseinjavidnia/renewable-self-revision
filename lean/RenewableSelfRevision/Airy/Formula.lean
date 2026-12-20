import RenewableSelfRevision.Airy.Optimization

/-! The continuum coefficient in the variable δ after optimization.
The discrete capacity statement is kept separate from this limit. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology Real

variable {ℓ a α : ℝ} (hl : 0 < ℓ) (ha : 0 < a) (ha' : a ≤ 1)
include hl ha ha'

theorem cost_limit :
    Tendsto (fun s => s^2*cost ℓ a s) (𝓝[>] (0:ℝ)) (𝓝 (coefficient ℓ a₁)) := by
  have hc : Continuous (coefficient ℓ) := by unfold coefficient; fun_prop
  rw [tendsto_order]
  constructor
  · intro b hb
    have hu := (hc.tendsto a₁).eventually_const_lt hb
    obtain ⟨c,hc₁,⟨hc₀,hc'⟩⟩ := (eventually_mem_nhdsWithin (a:=a₁) (s:=Iio a₁) |>.and
      (eventually_nhdsWithin_of_eventually_nhds ((eventually_gt_nhds root_pos).and hu))).exists
    have he : ∀ᶠ s in 𝓝 (0:ℝ), b < coefficient ℓ c - s^2*(ℓ+1) :=
      continuousAt_const.eventually_lt (by fun_prop) (by simpa using hc')
    filter_upwards [lower_cost hl ha ha' hc₀ hc₁,
      eventually_nhdsWithin_of_eventually_nhds he] with s h h'
    exact h'.trans_le h
  · intro b hb
    have hu := (hc.tendsto a₁).eventually_lt_const hb
    obtain ⟨_,_,hR,he⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
    obtain ⟨c,hc₁,hc',hn⟩ := negative_left hR.2
    have hp : coefficient ℓ c < b := he ⟨hR.1.trans hc₁,hc'⟩
    obtain ⟨C,_,hC⟩ := upper_cost hl ha ha' (root_pos.trans hc₁) hn
    have ht : ∀ᶠ s in 𝓝 (0:ℝ), coefficient ℓ c + s^2*C < b :=
      (show ContinuousAt (fun s : ℝ => coefficient ℓ c + s^2*C) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using hp)
    filter_upwards [eventually_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds ht] with s hs h
    exact (hC s hs).trans_lt h

theorem shortfall_limit :
    Tendsto (fun δ => (δ-ℓ*(1-a))^2 * (-Leak.optimum ℓ a δ))
      (𝓝[>] (ℓ*(1-a))) (𝓝 (2*a₁^3/27*ℓ^2)) := by
  have ht : Tendsto (fun δ => δ-ℓ*(1-a)) (𝓝[>] (ℓ*(1-a))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (ℓ*(1-a)))
        (continuous_id.tendsto (ℓ*(1-a)))).sub_const (ℓ*(1-a))
    filter_upwards [eventually_mem_nhdsWithin] with δ hd
    exact sub_pos.mpr (show ℓ*(1-a)<δ from hd)
  have h := (cost_limit hl ha ha').comp ht
  rw [show 2*a₁^3/27*ℓ^2 = coefficient ℓ a₁ by unfold coefficient; ring]
  simpa only [Function.comp_def,cost,add_sub_cancel] using h

omit ha ha' in
theorem airy (hα : 0 < α) (hα' : α < 1) :
    Tendsto (fun δ => (δ-ℓ*α)^2 * (-Leak.optimum ℓ (1-α) δ))
      (𝓝[>] (ℓ*α)) (𝓝 (2*a₁^3/27*ℓ^2)) := by
  simpa only [sub_sub_cancel] using shortfall_limit hl (sub_pos.mpr hα') (by linarith)

end RenewableSelfRevision.Airy
