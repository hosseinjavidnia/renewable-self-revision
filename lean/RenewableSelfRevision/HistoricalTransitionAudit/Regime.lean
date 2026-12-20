import RenewableSelfRevision.HistoricalTransitionAudit.Tail

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Shifts
open Real MeasureTheory ProbabilityTheory Finset Filter HistoricalDynamics.Shared

theorem difference {m : ℕ → ℝ} (hm : ∀ i, 0<m i) (h : 0<R m) :
    |L (fun i => m (i+1))-L m| ≤ |log (m 0)| + log 2 := by
  let a := R (fun i => m (i+1))
  have hb : 1≤a := lower (fun i => hm (i+1)) ((shift hm 1).2 h)
  have ha : 0<a := by linarith
  have he : a/m 0<R m := by rw [recurse hm h]; unfold a; linarith
  have h₁ := log_lt_log (div_pos ha (hm _)) he
  rw [log_div ha.ne' (hm _).ne'] at h₁
  have h₂ : R m ≤ a*exp |log (m 0)| *2 := by
    have hu : 1≤exp |log (m 0)| := one_le_exp (abs_nonneg _)
    have hv : (m 0)⁻¹ ≤ exp |log (m 0)| := by
      simpa [exp_neg, exp_log (hm _)] using exp_le_exp.mpr (neg_le_abs (log (m 0)))
    have hw := mul_le_mul_of_nonneg_left hv ha.le
    have hh := one_le_mul_of_one_le_of_one_le hb hu
    rw [recurse hm h,div_eq_mul_inv]
    change 1+a*(m 0)⁻¹ ≤ _
    linarith
  have h₃ := log_le_log h h₂
  rw [log_mul (mul_pos ha (exp_pos _)).ne' (by norm_num),
    log_mul ha.ne' (exp_pos _).ne',log_exp] at h₃
  change |log a-log (R m)|≤_
  rw [abs_le]
  constructor <;> linarith [le_abs_self (log (m 0)),log_nonneg (by norm_num : (1:ℝ)≤2)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (m : ℕ → Ω → ℝ) (hp : ∀ ω i, 0<m i ω) (me : ∀ i,Measurable (m i))
  (hi : iIndepFun m μ) (hd : ∀ i,IdentDistrib (m i) (m 0) μ μ)
  (hf : Integrable (fun ω => log (m 0 ω)) μ)

set_option maxHeartbeats 600000 in
include hp me hi hd hf in
theorem extinct (hu : (∫ ω, log (m 0 ω) ∂μ) ≤ 0) :
    ∀ᵐ ω ∂μ, ¬Summable (fun n => (product (fun i => m i ω) n)⁻¹) := by
  rcases zeroOne m hp me hi with hz|hz
  · have he : ∀ᵐ ω ∂μ, ¬(0<R (seq m 0 ω)) := ae_iff.mpr (by simpa using hz)
    exact he.mono fun ω h hs => h ((regular (hp ω)).mp hs)
  have he : ∀ᵐ ω ∂μ, 0<R (seq m 0 ω) := by
    apply ae_iff.mpr
    change μ {ω | 0<R (seq m 0 ω)}ᶜ = 0
    have hh : MeasurableSet {ω | 0<R (seq m 0 ω)} :=
      measurableSet_lt measurable_const (measurable_R.comp (measurable_pi_iff.2 fun _ => me _))
    rw [prob_compl_eq_one_sub hh,hz,tsub_self]
  have hs := (identical m me hi hd).comp measured
  exfalso
  refine hu.not_gt (sharedNecessary _ _ (m 0) hs ?_ ?_ ?_
    (ae_of_all _ fun ω => hp ω 0) hf ?_)
  · exact he.mono fun ω h => log_nonneg (lower (hp ω) h)
  · exact he.mono fun ω h =>
      log_nonneg (lower (fun i => hp ω (i+1)) ((shift (hp ω) 1).2 h))
  · refine (hf.abs.add (integrable_const (log 2))).mono'
      (hs.aemeasurable_snd.sub hs.aemeasurable_fst).aestronglyMeasurable ?_
    filter_upwards [he] with ω h
    simp only [Real.norm_eq_abs,Pi.add_apply,Function.comp_apply]
    exact difference (m:=fun i => m i ω) (hp ω) h
  · filter_upwards [he] with ω h
    have hh : 0<R (seq m 1 ω) := (shift (hp ω) 1).2 h
    rw [Function.comp_apply,Function.comp_apply,L,L,exp_log h,exp_log hh]
    exact recurse (hp ω) h

include hp me hi hd hf in
theorem threshold :
    ∀ᵐ ω ∂μ, (Summable (fun n => (product (fun i => m i ω) n)⁻¹) ↔
      0 < ∫ ω, log (m 0 ω) ∂μ) := by
  rcases le_or_gt (∫ ω, log (m 0 ω) ∂μ) 0 with h|h
  · exact (extinct m hp me hi hd hf h).mono fun _ hn => iff_of_false hn h.not_gt
  have hs := almostSure m hp hf (fun _ _ h' =>
    (hi.indepFun h').comp measurable_log measurable_log)
    (fun i => (hd i).comp measurable_log) h
  exact hs.mono fun _ hy => iff_of_true hy h

end RenewableSelfRevision.HistoricalTransitionAudit.Shifts
