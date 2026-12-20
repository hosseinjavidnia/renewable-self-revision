import RenewableSelfRevision.HistoricalTransitionAudit.Flux

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Flux
open Predictor Matrix MeasureTheory Set Real Finset HistoricalDynamics Filter Topology
open scoped Matrix Matrix.Norms.Operator Classical ENNReal NNReal
variable {S : Type} [Fintype S] {G : Matrix S S ℝ} {T : ℝ}

/-- The tail is tested at integer times only. -/
theorem contracts (hk : Killed G)
    (ht : ∀ i,Tendsto (fun n : ℕ => ∑ j,flow G n i j) atTop (𝓝 0)) :
    ∃ T : ℝ,0 < T ∧ ‖flow G T‖ < 1 := by
  have he : ∀ᶠ n : ℕ in atTop,∀ i,∑ j, flow G n i j < 1 :=
    eventually_all.mpr fun i => (ht i).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n,hn,hu⟩ := (he.and (eventually_gt_atTop 0)).exists
  refine ⟨n,by positivity,?_⟩
  rw [Matrix.linfty_opNorm_def]
  change ((↑(_ : ℝ≥0)) : ℝ) < ((↑(1 : ℝ≥0)) : ℝ)
  rw [NNReal.coe_lt_coe,Finset.sup_lt_iff (by exact zero_lt_one)]
  intro i _
  rw [←NNReal.coe_lt_coe,NNReal.coe_sum,NNReal.coe_one]
  simpa only [coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg
    ((hk.subkernel (show 0 ≤ (n:ℝ) by positivity)).nn _ _)] using hn i

theorem exhaust (hT : 0 < T) {g : ℝ → ℝ} (hc : Continuous g)
    (hg : ∀ t,0 ≤ t → 0 ≤ g t) {r : ℝ}
    (ht : Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..(n*T),g t) atTop (𝓝 r)) :
    (∫⁻ t in Ioi (0 : ℝ),ENNReal.ofReal (g t)) = ENNReal.ofReal r := by
  let f (n : ℕ) := (Ioc (0:ℝ) (n*T)).indicator (fun t => ENNReal.ofReal (g t))
  have hm (n) : Measurable (f n) := (hc.measurable.ennreal_ofReal).indicator measurableSet_Ioc
  have hu : Monotone f := fun i j hij => indicator_le_indicator_of_subset
    (Ioc_subset_Ioc_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT.le))
    (fun _ => bot_le)
  have he (t : ℝ) :
      (Ioi (0:ℝ)).indicator (fun s => ENNReal.ofReal (g s)) t = ⨆ n, f n t := by
    apply le_antisymm
    · by_cases h : 0 < t
      · obtain ⟨n,hn⟩ := exists_nat_gt (t/T)
        have hi : t ∈ Ioc (0:ℝ) (n*T) := ⟨h,((div_lt_iff₀ hT).mp hn).le⟩
        exact le_iSup_of_le n (le_of_eq (by simp [f,h,hi]))
      simp [h]
    apply iSup_le
    exact fun _ => indicator_le_indicator_of_subset Set.Ioc_subset_Ioi_self (fun _ => bot_le) t
  rw [←lintegral_indicator measurableSet_Ioi]
  simp_rw [he]
  rw [lintegral_iSup hm hu]
  apply tendsto_nhds_unique (tendsto_atTop_iSup (fun i j h => lintegral_mono (hu h)))
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards with n
  have hp : (0:ℝ) ≤ n*T := by positivity
  simp only [Function.comp_apply,f,lintegral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le hp]
  exact ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t hu => hg t hu.1.le))

def row (v : S → ℝ) (i : S) : Matrix S S ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap {
    toFun := fun M => (M *ᵥ v) i
    map_add' := by intro x y;rw [Matrix.add_mulVec,Pi.add_apply]
    map_smul' := by intro r x;rw [Matrix.smul_mulVec,Pi.smul_apply];rfl }

theorem sign (hk : Killed G) {v : S → ℝ} (hv : ∀ j,0 ≤ v j)
    (i : S) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ (flow G t *ᵥ v) i :=
  sum_nonneg fun j _ => mul_nonneg ((hk.subkernel ht).nn i j) (hv j)

variable [Nonempty S]

theorem weighted (hk : Killed G) (hT : 0 < T) (ht : ‖flow G T‖ < 1)
    {v : S → ℝ} (hv : ∀ j,0 ≤ v j) (i : S) :
    (∫⁻ t in Ioi (0 : ℝ),ENNReal.ofReal (t*(flow G t *ᵥ v) i)) =
    ENNReal.ofReal (((-G)⁻¹ ^ 2 *ᵥ v) i) := by
  have hc : Continuous (flow G) := continuous_iff_continuousAt.mpr
    (fun t => (backward G t).continuousAt)
  have hd : Continuous (fun t : ℝ => t • flow G t) := continuous_id.smul hc
  have hu : Continuous (fun t : ℝ => t*(flow G t *ᵥ v) i) :=
    continuous_id.mul ((row v i).continuous.comp hc)
  apply exhaust hT hu (fun t h => mul_nonneg h (sign hk hv i t h))
  have he (n : ℕ) : (∫ t in (0:ℝ)..(n*T), t*(flow G t *ᵥ v) i) =
      row v i (moment G (n*T)) := by
    rw [moment,←(row v i).intervalIntegral_comp_comm (hd.intervalIntegrable _ _)]
    congr 1
    ext t
    rw [map_smul,smul_eq_mul]
    rfl
  simp_rw [he]
  exact ((row v i).continuous.tendsto _).comp (phaseLimits G hT ht).2

end RenewableSelfRevision.HistoricalTransitionAudit.Flux
