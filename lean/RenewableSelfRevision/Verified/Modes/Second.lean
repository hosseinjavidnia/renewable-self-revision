import RenewableSelfRevision.Verified.Modes.Physical

/-! A dominated lower approximation to the parallelogram identity.
This upgrade from pathwise to square-mean convergence does not assume
integrability of the path supremum. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

variable {O : Type*} [MeasurableSpace O] {P : Measure O} [IsProbabilityMeasure P]

theorem square {Y : O → ℝ} {v : ℝ≥0} (h : HasLaw Y (gaussianReal 0 v) P) :
    MemLp Y 2 P ∧ (∫ x, Y x ^ 2 ∂P) = v := by
  letI : HasGaussianLaw Y P := ⟨by rw [h.map_eq]; infer_instance⟩
  have hm : MemLp Y 2 P := HasGaussianLaw.memLp_two
  have hz : (∫ x, Y x ∂P) = 0 := by rw [h.integral_eq]; exact integral_id_gaussianReal
  have e := h.variance_eq
  rw [variance_eq_sub hm,variance_id_gaussianReal,hz] at e
  exact ⟨hm,by simpa using e⟩

omit [IsProbabilityMeasure P] in
theorem square_limit {Y : ℕ → O → ℝ} {Z : O → ℝ}
    (hy : ∀ n, MemLp (Y n) 2 P) (hz : MemLp Z 2 P)
    (hp : ∀ᵐ w ∂P, Tendsto (fun n => Y n w) atTop (𝓝 (Z w)))
    (hv : Tendsto (fun n => ∫ w, (Y n w)^2 ∂P) atTop (𝓝 (∫ w, Z w ^ 2 ∂P))) :
    Tendsto (fun n => ∫ w, (Y n w - Z w)^2 ∂P) atTop (𝓝 0) := by
  let F (n : ℕ) (w : O) := min ((Y n w + Z w)^2) (4 * Z w ^ 2)
  have h4 := hz.integrable_sq.const_mul 4
  have hm (n) : AEStronglyMeasurable (F n) P :=
    (((hy n).add hz).integrable_sq.aemeasurable.min h4.aemeasurable).aestronglyMeasurable
  have hB (n) (w) : ‖F n w‖ ≤ 4 * Z w ^ 2 := by
    have := le_min (sq_nonneg (Y n w + Z w)) (show 0 ≤ 4 * Z w ^ 2 by positivity)
    rw [Real.norm_eq_abs,abs_of_nonneg this]
    exact min_le_right _ _
  have hl : Tendsto (fun n => ∫ w, F n w ∂P) atTop (𝓝 (4 * ∫ w, Z w ^ 2 ∂P)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_of_dominated_convergence _ hm h4
      (fun n => Eventually.of_forall (hB n)) ?_
    filter_upwards [hp] with w hw
    have e : min ((Z w + Z w)^2) (4 * Z w ^ 2) = 4 * Z w ^ 2 := by
      rw [show (Z w + Z w)^2 = 4 * Z w ^ 2 by ring,min_self]
    exact e ▸ (((hw.add (tendsto_const_nhds (x:=Z w))).pow 2).min
      (tendsto_const_nhds (x:=4 * Z w ^ 2)))
  have ht := ((hv.const_mul (2:ℝ)).add (tendsto_const_nhds (x:=2 * ∫ w, Z w ^ 2 ∂P))).sub hl
  rw [show 2 * (∫ w, Z w ^ 2 ∂P) + 2 * (∫ w, Z w ^ 2 ∂P) - 4 * (∫ w, Z w ^ 2 ∂P) = 0
    by ring] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
  have hf : Integrable (F n) P := h4.mono' (hm n) (Eventually.of_forall (hB n))
  have h1 := (hy n).integrable_sq.const_mul 2
  have h2 := hz.integrable_sq.const_mul 2
  have h3 : Integrable (fun w => (Y n w - Z w)^2) P := ((hy n).sub hz).integrable_sq
  rw [le_sub_iff_add_le,← integral_add h3 hf,
    ← integral_const_mul,← integral_const_mul,← integral_add h1 h2]
  refine integral_mono (h3.add hf) (h1.add h2) ?_
  intro w
  change (Y n w-Z w)^2 + F n w ≤ 2*Y n w^2 + 2*Z w^2
  have hmin : F n w ≤ (Y n w+Z w)^2 := min_le_left _ _
  nlinarith only [hmin]

end RenewableSelfRevision.Modes

