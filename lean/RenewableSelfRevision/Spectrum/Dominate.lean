import RenewableSelfRevision.Spectrum.Power

/-! Strong convergence on a countable mesh from a uniform bound on mass. -/
noncomputable section
namespace RenewableSelfRevision.Spectrum
open Set Filter Topology MeasureTheory Energy TraceWalk TraceOperator Markov.Law
open scoped RealInnerProductSpace Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) {v : ι → ℝ} (m : ι → ℝ)
  {G : Set (ι → ℝ)} {γ t B : ℝ} (hv : ∀ i, 0 < v i)
  (hD : Diagonal v D) (hg : Joint.Geometry G γ)

theorem dominated (F : ℕ → Energy.Space ι) (g H : (ι → ℝ) → ℝ) (hH : MemLp H 2 volume)
    (hu : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    (hb : ∀ᶠ n in atTop, ∀ᵐ x ∂volume, ‖F n x‖ ≤ ‖H x‖) :
    ∃ f : Energy.Space ι, ⇑f =ᵐ[volume] g ∧ Tendsto F atTop (𝓝 f) := by
  have hh : ∀ᵐ x ∂volume, ∀ᶠ n in atTop, ‖F n x‖ ≤ ‖H x‖ := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hb
    have hh : ∀ᵐ x ∂volume, ∀ n : {n // N ≤ n}, ‖F n.val x‖ ≤ ‖H x‖ :=
      ae_all_iff.mpr fun n => hN n.val n.property
    filter_upwards [hh] with x hx
    exact eventually_atTop.2 ⟨N,fun n h => hx ⟨n,h⟩⟩
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (Lp.memLp (F n)).aestronglyMeasurable) hu
  have hg : ∀ᵐ x ∂volume, ‖g x‖ ≤ ‖H x‖ := by
    filter_upwards [hu,hh] with x hx hy
    exact le_of_tendsto hx.norm hy
  have hl := hH.of_le hm hg
  let f := hl.toLp g
  have he : ⇑f =ᵐ[volume] g := hl.coeFn_toLp
  refine ⟨f,he,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hj : Tendsto (fun n => ∫ x, (F n x - g x)^2) atTop (𝓝 (∫ _ : ι → ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => 4*(H x)^2)
    · exact Eventually.of_forall fun n =>
        (((Lp.memLp (F n)).aestronglyMeasurable.sub hm).pow 2)
    · filter_upwards [hb] with n hn
      filter_upwards [hn,hg] with x hx hy
      have ha := (norm_sub_le (F n x) (g x)).trans (add_le_add hx hy)
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hz := pow_le_pow_left₀ (norm_nonneg _) ha 2
      simp only [Real.norm_eq_abs,← two_mul,mul_pow,sq_abs] at hz
      nlinarith
    · exact hH.integrable_sq.const_mul 4
    · filter_upwards [hu] with x hx
      simpa using (hx.sub_const (g x)).pow 2
  rw [integral_zero] at hj
  have ht := hj.sqrt
  rw [Real.sqrt_zero] at ht
  refine ht.congr fun n => ?_
  rw [show (∫ x, (F n x-g x)^2) = ‖F n-f‖^2 by
    rw [Energy.norm_sq]; apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (F n) f,he] with x hx hy
    rw [hx,Pi.sub_apply,hy],Real.sqrt_sq (norm_nonneg _)]

end RenewableSelfRevision.Spectrum
