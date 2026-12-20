import RenewableSelfRevision.Wiener.TiltPath

/-! Compact time version of terminal tilting. The compact parameter set
may govern both the terminal linear functional and an arbitrary measurable
event. The second moment bound is uniform over all such events. -/
noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open scoped NNReal
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (L : (ι → ℝ) →L[ℝ] E)
    {T : ℝ} (hT : 0 ≤ T)

def lastTime : Time T := ⟨T,hT,le_refl _⟩

def terminalWeight (hT : 0 ≤ T) (g : E →L[ℝ] ℝ) (w : C(Time T,E)) :=
  Real.exp (g (w (lastTime hT)))

def translate (T : ℝ) (m : E) (w : C(Time T,E)) :=
  w + restrictPath T (line m)

omit [NormedSpace ℝ E] in
@[fun_prop] theorem window_eval (t : Time T) : Measurable (fun w : C(Time T,E) => w t) :=
  (ContinuousMap.measurable_iff_eval id).mp measurable_id t

@[fun_prop] theorem translate_measurable (T : ℝ) (m : E) : Measurable (translate T m) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun t => (window_eval t).add measurable_const

@[fun_prop] theorem terminal_measurable (g : E →L[ℝ] ℝ) :
    Measurable (terminalWeight hT g) :=
  (g.continuous.measurable.comp (window_eval (lastTime hT))).exp

omit [DecidableEq ι] in
theorem terminal_integrable (g : E →L[ℝ] ℝ) :
    Integrable (terminalWeight hT g) (window L T) :=
  (integrable_map_measure (terminal_measurable hT g).aestronglyMeasurable
    (restrictPath_measurable T).aemeasurable).mpr (weight_integrable L g ⟨T,hT⟩)

theorem terminal_moment (g : E →L[ℝ] ℝ) :
    (∫ w, terminalWeight hT g w ∂window L T) = Real.exp (T * (energy L g:ℝ) / 2) := by
  rw [window,integral_map (restrictPath_measurable T).aemeasurable
    (terminal_measurable hT g).aestronglyMeasurable]
  exact weight_moment L g ⟨T,hT⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem terminal_sq (g : E →L[ℝ] ℝ) (w : C(Time T,E)) :
    terminalWeight hT g w ^ 2 = terminalWeight hT ((2:ℝ) • g) w := by
  simp [terminalWeight,sq,← Real.exp_add,two_mul]

omit [DecidableEq ι] in
theorem terminal_restricted (g : E →L[ℝ] ℝ) {A : Set C(Time T,E)} (ha : MeasurableSet A) :
    Integrable (A.indicator (terminalWeight hT g)) (window L T) ∧
    Integrable (fun w => A.indicator (terminalWeight hT g) w ^ 2) (window L T) := by
  refine ⟨(terminal_integrable L hT g).indicator ha,?_⟩
  have e : (fun w => A.indicator (terminalWeight hT g) w ^ 2) =
      A.indicator (terminalWeight hT ((2:ℝ) • g)) := by
    funext w
    by_cases hw : w ∈ A <;> simp [hw,terminal_sq]
  rw [e]
  exact (terminal_integrable L hT _).indicator ha

theorem terminal_second_bound (g : E →L[ℝ] ℝ) {A : Set C(Time T,E)} (ha : MeasurableSet A) :
    (∫ w, A.indicator (terminalWeight hT g) w ^ 2 ∂window L T) ≤
      Real.exp (T * (energy L ((2:ℝ) • g):ℝ) / 2) := by
  rw [← terminal_moment L hT]
  apply integral_mono (terminal_restricted L hT g ha).2 (terminal_integrable L hT _)
  intro w
  rw [← terminal_sq hT]
  by_cases hw : w ∈ A
  · simp [hw]
  · simpa [hw] using sq_nonneg (terminalWeight hT g w)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
@[fun_prop] theorem energy_continuous : Continuous (fun g => (energy L g:ℝ)) := by
  simp_rw [energy_real]
  exact continuous_finset_sum _ fun _ _ => (continuous_id.clm_apply continuous_const).pow 2

omit [DecidableEq ι] in
theorem compact_prices {P : Type*} [TopologicalSpace P] {K : Set P}
    (hK : IsCompact K) {g : P → E →L[ℝ] ℝ} (hg : Continuous g) :
    ∃ C : ℝ, ∀ p ∈ K, ∀ A : Set C(Time T,E), MeasurableSet A →
      (∫ w, A.indicator (terminalWeight hT (g p)) w ^ 2 ∂window L T) ≤ C := by
  classical
  have hc : Continuous (fun p => Real.exp (T * (energy L ((2:ℝ) • g p):ℝ) / 2)) :=
    (continuous_const.mul ((energy_continuous L).comp (continuous_const.smul hg))).div_const _
      |>.rexp
  obtain ⟨C,hC⟩ := hK.bddAbove_image hc.continuousOn
  exact ⟨C,fun p hp _ ha =>
    (terminal_second_bound L hT _ ha).trans (hC ⟨p,hp,rfl⟩)⟩

variable [CompleteSpace E]

theorem terminal_event (g : E →L[ℝ] ℝ) {A : Set C(Time T,E)} (ha : MeasurableSet A) :
    (∫ w in A, terminalWeight hT g w ∂window L T) =
      Real.exp (T * (energy L g:ℝ) / 2) *
        (window L T).real (translate T (drift L g) ⁻¹' A) := by
  rw [window,setIntegral_map ha (terminal_measurable hT g).aestronglyMeasurable
    (restrictPath_measurable T).aemeasurable, Measure.real,
    Measure.map_apply (restrictPath_measurable _) ((translate_measurable _ _ ) ha)]
  exact weight_window L g ⟨T,hT⟩ ha

end RenewableSelfRevision.Wiener
