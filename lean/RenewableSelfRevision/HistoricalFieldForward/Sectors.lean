import RenewableSelfRevision.HistoricalFieldForward.Moving

/-! Continuity in elapsed time from exact-count sectors, with a locally
uniform geometric majorant. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Hold
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)

def piece (f : H → ℂ) (n : ℕ) (t : ℝ) (x : H) := ∫ y, f y ∂L.sector t n x

theorem dom (x : H) (n : ℕ) (t : ℝ) : L.sector t n x ≤ L.total t x := by
  rw [Interlace.total,Kernel.sum_apply]
  exact Measure.le_sum _ _

instance finite (t : ℝ) (n : ℕ) : IsFiniteKernel (L.sector t n) := by
  refine ⟨1,ENNReal.one_lt_top,?_⟩
  intro x
  exact ((dom L x n t) univ).trans_eq (measure_univ)

theorem part_test {f : H → ℂ} (hf : Test f) (n) (t) : Test (piece L f n t) := by
  refine ⟨hf.1.stronglyMeasurable.integral_kernel.measurable,fun x => ?_⟩
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hf.2)).trans ?_
  rw [one_mul,Measure.real_def]
  exact (ENNReal.toReal_mono (measure_ne_top (L.total t x) univ)
    ((dom L x n t) univ)).trans_eq (by simp)

theorem piece_bound {f : H → ℂ} (hf : Test f) (n) (x : H)
    {t T : ℝ} (ht : t ≤ T) (hT : L.now x ≤ T) :
    ‖piece L f n t x‖ ≤ (1-exp (-(L.B*(T-L.now x))))^n := by
  have hb : 0 ≤ L.B := (L.bound x).1.trans (L.bound x).2
  have hp := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hb (sub_nonneg.mpr hT))))
  have he : L.sector t n x univ ≤ L.iter t n x univ := by
    have hu := L.sector_le t n x (fun _ => 1) (fun _ => le_rfl)
    simpa using hu
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hf.2)).trans ?_
  rw [one_mul,Measure.real_def]
  have h := (L.iter_bound t (L.now x) n x le_rfl)
  have hc : ENNReal.ofReal (1-exp (-(L.B*(t-L.now x)))) ≤
      ENNReal.ofReal (1-exp (-(L.B*(T-L.now x)))) := by gcongr
  refine (ENNReal.toReal_mono (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (he.trans (h.trans (pow_le_pow_left₀ (zero_le _) hc n)))).trans_eq ?_
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal hp]

variable [TopologicalSpace H]

theorem piece_cont (h : L.Regular) {f : H → ℂ} (hf : Test f) (hc : Continuous f)
    (n) (x : H) : Continuous (fun t => piece L f n t x) := by
  induction n generalizing x with
  | zero =>
    have he (t) : piece L f 0 t x = L.R x t • f (L.advance x t) := by
      rw [piece,Interlace.sector,Interlace.iter,Kernel.comp_id,silent_test L _ _ hf]
    rw [funext he]
    have hm : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
    exact ((L.regular_R h).comp hm).smul (hc.comp (h.flow.comp hm))
  | succ n ih =>
    have he (t) : piece L f (n+1) t x = ∫ y, piece L f n t y ∂L.first t x := by
      have hi := hf.int (L.sector t (n+1) x)
      rw [piece]
      rw [L.sector_succ] at hi ⊢
      exact Kernel.integral_comp hi
    rw [funext he]
    exact moving L x (part_test L hf n) ih

theorem cont (h : L.Regular) {f : H → ℂ} (hf : Test f) (hc : Continuous f)
    (x : H) : Continuous (fun t => eval L f t x) := by
  have he (t) : eval L f t x = ∑' n, piece L f n t x := by
    have hi := hf.int (L.total t x)
    unfold eval
    rw [Interlace.total,Kernel.sum_apply] at hi ⊢
    exact integral_sum_measure hi
  rw [funext he]
  refine continuous_iff_continuousAt.mpr fun t => ?_
  let T := max (L.now x) t + 1
  have hu : t < T := by unfold T; linarith [le_max_right (L.now x) t]
  have hv : L.now x ≤ T := by unfold T; linarith [le_max_left (L.now x) t]
  have hb : 0 ≤ L.B := (L.bound x).1.trans (L.bound x).2
  have hp := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg hb (sub_nonneg.mpr hv))))
  have hh := summable_geometric_of_lt_one hp (sub_lt_self _ (exp_pos _))
  exact (continuousOn_tsum (s:=Iic T) (fun n => (piece_cont L h hf hc n x).continuousOn)
    hh (fun n _ h => piece_bound L hf n x h hv)).continuousAt (ge_mem_nhds hu)

end Hold

end RenewableSelfRevision.HistoricalFieldForward
