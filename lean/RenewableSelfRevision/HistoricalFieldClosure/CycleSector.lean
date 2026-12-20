import RenewableSelfRevision.HistoricalFieldClosure.CycleBounds

/-! Exact conditional count recursion and exchange of deterministic jump time
and full primitive noise path. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldAudit
open scoped NNReal
namespace Cycle
variable {ι : Type*} [Fintype ι]
variable (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    (G : Gate (Unit × (ι → ℝ))) {r : ℝ} (hr : 0 < r)

def term (A : Set (E ι)) (n : ℕ) (i : Fin 6) (y : ι → ℝ) (s : ℝ) (w : ι → Path) :=
  (L m c G hr).sector 1 n (point m i y s w) (Prod.snd ⁻¹' A)

variable {A : Set (E ι)}

theorem exact_zero (hA : MeasurableSet A) (i : Fin 6) (y : ι → ℝ) (s : ℝ) (w : ι → Path) :
    term m c G hr A 0 i y s w = (L m c G hr).W (point m i y s w) 1 *
      A.indicator (fun _ => 1) (i,(),shift m c i y s 1 + Noise.z m w 1) := by
  rw [term,Interlace.sector,Interlace.iter,Kernel.comp_id,
    Interlace.silent_event _ _ _ (measurable_snd hA),advance]
  rfl

theorem exact_succ (hA : MeasurableSet A) (hg : ∀ z, 0 < G.read z)
    (n : ℕ) (i : Fin 6) (y : ι → ℝ) (s : ℝ) (w : ι → Path) :
    term m c G hr A (n+1) i y s w =
    ∫⁻ u in Ioc s 1, (L m c G hr).p (point m i y s w) u *
      term m c G hr A n (i+1) (shift m c i y s u) u w := by
  have hf := ((L m c G hr).sector 1 n).measurable_coe (measurable_snd hA)
  rw [term,Interlace.sector_succ,Kernel.comp_apply' _ _ _ (measurable_snd hA),
    Interlace.first_test _ _ _ hf]
  refine lintegral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [advance,jump _ _ _ _ _ _ _ _ hg hf]
  rfl

theorem joint_meas (hA : MeasurableSet A)
    (n : ℕ) (i : Fin 6) (y : ι → ℝ) (s : ℝ) :
    Measurable (fun p : (ι → Path) × ℝ =>
      term m c G hr A n (i+1) (shift m c i y s p.2) p.2 p.1) := by
  have hz : Measurable (fun p : (ι → Path) × ℝ =>
      point m (i+1) (shift m c i y s p.2) p.2 p.1) := by
    apply Continuous.measurable
    unfold point shift Noise.z Noise.term
    fun_prop
  exact (((L m c G hr).sector 1 n).measurable_coe (measurable_snd hA)).comp hz

theorem swap_aux {Y : Type*} [MeasurableSpace Y]
    {F : Y → ℝ → ℝ≥0∞} (hF : Measurable (Function.uncurry F))
    {q : ℝ → ℝ≥0∞} (hq : Measurable q)
    (μ : Measure Y) (ν : Measure ℝ) [SFinite μ] [SFinite ν] :
    (∫⁻ y, ∫⁻ u, q u * F y u ∂ν ∂μ) = ∫⁻ u, q u * ∫⁻ y, F y u ∂μ ∂ν := by
  have hm : Measurable (Function.uncurry (fun y u => q u * F y u)) :=
    (hq.comp measurable_snd).mul hF
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr_ae (Eventually.of_forall fun u => ?_)
  exact lintegral_const_mul _ (show Measurable (fun y => F y u)
    from hF.comp (measurable_id.prodMk measurable_const))

theorem swap (hA : MeasurableSet A)
    (n : ℕ) (i : Fin 6) (y : ι → ℝ) (s : ℝ) (B : ι → ℝ)
    {q : ℝ → ℝ≥0∞} (hq : Measurable q) :
    (∫⁻ w in Noise.good m B, ∫⁻ u in Ioc s (s+1/6),
      q u * term m c G hr A n (i+1) (shift m c i y s u) u w ∂volume ∂Noise.law ι) =
    ∫⁻ u in Ioc s (s+1/6), q u *
      ∫⁻ w in Noise.good m B, term m c G hr A n (i+1) (shift m c i y s u) u w ∂Noise.law ι := by
  exact swap_aux (F:=fun w u =>
    term m c G hr A n (i+1) (shift m c i y s u) u w)
    (joint_meas m c G hr hA n i y s) hq _ _

end Cycle
end RenewableSelfRevision.HistoricalFieldClosure
