import RenewableSelfRevision.Service.Box

/-! The strict ceiling and the closed ceiling have the same decay rate.
No finite-time atomlessness claim is used for this conclusion. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov.Law MeasureTheory Coefficient Upper Joint Filter Topology
variable {ι κ E : Type*} [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (X : E →L[ℝ] (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)

theorem strict_limit :
    Tendsto (fun T => -Real.log (strictMass X L T)/T) atTop
      (𝓝 (-fullPressure X (box κ) L 0)) := by
  have h := box_geometry (κ:=κ)
  have he := (full_limit X _ L 0 h.down h.nn h.compact.isClosed h.pos h.box).neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_right
      (Real.log_le_log (strict_pos X L ht.le)
        (strict_sandwich X L ht.le (b:=1/2) (by norm_num) (by norm_num)).2) ht.le)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [neg_div]
    exact neg_le_neg (strict_bound X L ht)

theorem chi_eq : chi X L = -fullPressure X (box κ) L 0 := by
  apply ciSup_eq_of_forall_le_of_forall_lt_exists_gt
  · intro t
    rw [neg_div]
    exact neg_le_neg (strict_bound X L t.property)
  · intro c hc
    obtain ⟨t,h,h'⟩ :=
      ((strict_limit X L).eventually_const_lt hc |>.and (eventually_gt_atTop (0:ℝ))).exists
    exact ⟨⟨t,h'⟩,h⟩

theorem chi_limit :
    Tendsto (fun T => -Real.log (strictMass X L T)/T) atTop (𝓝 (chi X L)) := by
  rw [chi_eq]
  exact strict_limit X L

theorem chi_pos [DecidableEq ι] (j : κ)
    (hv : 0 < Wiener.energy L ((ContinuousLinearMap.proj j).comp X)) : 0 < chi X L := by
  have h := box_geometry (κ:=κ)
  rw [chi_eq]
  exact neg_pos.mpr (zero_price_negative X _ L h.down h.nn h.compact.isClosed h.pos h.box
    j (fun y hy => h.cap y hy j) hv)

theorem trivial_price {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    (⨅ z : V, fullPressure X (box κ) L (priceMap (0 : E →L[ℝ] V) z)) = -chi X L := by
  have h (z : V) : priceMap (0 : E →L[ℝ] V) z = 0 := by ext; simp [priceMap]
  simp_rw [h]
  rw [ciInf_const,chi_eq,neg_neg]

end RenewableSelfRevision.Service
