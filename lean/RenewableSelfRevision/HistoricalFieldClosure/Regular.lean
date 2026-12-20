import RenewableSelfRevision.HistoricalFieldClosure.Activity

/-! Continuity of each exact-count expectation. Only rate-weighted marks
must be continuous, so zero-rate and absorbing phases are permitted. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure.Interlace
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)
variable [TopologicalSpace H] [BorelSpace H]

def Represents (f : H → ℝ) (u : H → ℝ≥0∞) := Continuous f ∧ (∀ x, 0 ≤ f x) ∧
  ∀ x, ENNReal.ofReal (f x) = u x

structure Regular : Prop where
  now : Continuous L.now
  flow : Continuous (Function.uncurry L.advance)
  rate : Continuous L.rate
  mark : ∀ f : H → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
    ∃ g, Represents g (fun x => ENNReal.ofReal (L.rate x) *
      ∫⁻ y, ENNReal.ofReal (f y) ∂L.mark x)

omit [MeasurableSpace H] [BorelSpace H] in
theorem param {F : H → ℝ → ℝ} (hf : Continuous (Function.uncurry F)) {s : H → ℝ}
    (hs : Continuous s) (t : ℝ) : Continuous (fun x => ∫ u in Ioc (s x) t, F x u) := by
  let k (x) := min (s x) t
  have he (x) : (∫ u in Ioc (s x) t, F x u) = ∫ u in k x..t, F x u := by
    rcases le_total (s x) t with h|h
    · simp [k,min_eq_left h,intervalIntegral.integral_of_le h]
    · simp [k,min_eq_right h,Ioc_eq_empty (not_lt.mpr h)]
  have he' (x) : (∫ u in Ioc (s x) t, F x u) = -(∫ u in t..k x, F x u) := by
    rw [he,intervalIntegral.integral_symm]
  rw [funext he']
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf
    (hs.min continuous_const)).neg

omit [BorelSpace H] in
theorem regular_R (h : L.Regular) : Continuous (Function.uncurry L.R) := by
  let F (z : H × ℝ) (t) := L.intensity z.1 t
  have hf : Continuous (Function.uncurry F) := (h.rate.comp h.flow).comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  let a (z : H × ℝ) := min (L.now z.1) z.2
  have ha : Continuous a := (h.now.comp continuous_fst).min continuous_snd
  have e (z : H × ℝ) : Function.uncurry L.R z =
      exp (-((∫ u in (0:ℝ)..z.2, F z u) - ∫ u in (0:ℝ)..a z, F z u)) := by
    have hc : Continuous (F z) := L.hc _
    rw [intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
    rcases le_total (L.now z.1) z.2 with he|he
    · simp only [a,min_eq_left he,intervalIntegral.integral_of_le he];rfl
    · simp [Function.uncurry,R,a,min_eq_right he,Ioc_eq_empty (not_lt.mpr he)]
  rw [funext e]
  exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    hf continuous_snd).sub
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf ha)).neg.rexp

omit [MeasurableSpace H] [BorelSpace H] in
theorem section_cont {F : H → ℝ → ℝ} (hf : Continuous (Function.uncurry F)) (x : H) :
    Continuous (F x) := hf.comp (show Continuous (fun t : ℝ => (x,t))
      from continuous_const.prodMk continuous_id)

theorem regular_sector (h : L.Regular) {f : H → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x)
    (t : ℝ) (n : ℕ) :
    ∃ g, Represents g (fun x => ∫⁻ y, ENNReal.ofReal (f y) ∂L.sector t n x) := by
  have hm := hf.measurable.ennreal_ofReal
  induction n with
  | zero =>
    refine ⟨fun x => L.R x t * f (L.advance x t),
      ((L.regular_R h).comp (continuous_id.prodMk continuous_const)).mul
        ((hf.comp h.flow).comp (continuous_id.prodMk continuous_const)),
      fun x => mul_nonneg (exp_pos _).le (hp _),fun x => ?_⟩
    dsimp only
    rw [sector,iter,Kernel.comp_id,L.silent_test _ _ hm,
      ENNReal.ofReal_mul (show 0 ≤ L.R x t from (exp_pos _).le)]
    rfl
  | succ n ih =>
    obtain ⟨g,hg,hp',he⟩ := ih
    obtain ⟨k,hk,hk',he'⟩ := h.mark g hg hp'
    let F (x : H) (u : ℝ) := L.R x u * k (L.advance x u)
    have hF : Continuous (Function.uncurry F) := (L.regular_R h).mul (hk.comp h.flow)
    have h0 (x u) : 0 ≤ F x u := mul_nonneg (exp_pos _).le (hk' _)
    refine ⟨fun x => ∫ u in Ioc (L.now x) t, F x u,param (F:=F) hF h.now t,
      fun x => integral_nonneg (h0 x),fun x => ?_⟩
    dsimp only
    have hc : Continuous (F x) := section_cont hF x
    have hi : IntegrableOn (F x) (Ioc (L.now x) t) :=
      hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (h0 x)),L.sector_succ,
      Kernel.lintegral_comp _ _ _ hm,L.first_test _ _ hm.lintegral_kernel]
    refine lintegral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [F]
    have hr : 0 ≤ L.R x u := (exp_pos _).le
    rw [ENNReal.ofReal_mul hr,he',p,ENNReal.ofReal_mul hr,mul_assoc]
    dsimp only at he
    simp_rw [he]
    rfl

end RenewableSelfRevision.HistoricalFieldClosure.Interlace
