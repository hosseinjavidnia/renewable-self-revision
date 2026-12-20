import RenewableSelfRevision.Spill.Concavity
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real Coefficient LogConcave
open scoped NNReal Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T γ : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

def quadratic (g : E →L[ℝ] ℝ) := (Wiener.energy L g:ℝ) / 2

def pass (T : ℝ) := Wiener.project X T ⁻¹' Wiener.reflectedEvent T G 0

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem pass_m (hg : Joint.Geometry G γ) (T : ℝ) : MeasurableSet (pass X G T) :=
  (Wiener.project_continuous X T).measurable (Wiener.reflected_closed T hg.compact.isClosed 0).measurableSet

theorem translate_mass (hd : Joint.Geometry G γ) (ht : 0 ≤ T) (g : E →L[ℝ] ℝ) :
    Upper.fullMass X G L g T = exp (T * quadratic L g) * sectionProb X G L T g := by
  have ha := pass_m X G hd T
  have hh := (Wiener.translate_measurable T (Wiener.drift L g)) ha
  have he := (Wiener.restrictPath_measurable T) hh
  rw [Upper.full_eq X G L g ht hd.compact.isClosed,Upper.brownianMass,←show pass X G T = Wiener.project X T ⁻¹' Wiener.reflectedEvent T G 0 from rfl,
    Wiener.terminal_event L ht g ha,quadratic,mul_div_assoc]
  congr 1
  rw [Wiener.window,Measure.real,Measure.map_apply (Wiener.restrictPath_measurable _) hh,
    ← Measure.real,← setIntegral_one_eq_measureReal,← integral_indicator he,sectionProb]
  apply integral_congr_ae
  filter_upwards [Wiener.starts_zero L] with w hw
  have h₀ : Wiener.shift (linearDrift L g) w 0 = 0 := by simp [hw]
  have hi := Upper.window_event (T:=T) X G h₀ 0
  have hs : (Wiener.restrictPath T w ∈ Wiener.translate T (Wiener.drift L g) ⁻¹' pass X G T) ↔
      w ∈ continuousEvent (tiltedUse X L g) (Upper.region G) T 0 := hi
  by_cases hx : w ∈ continuousEvent (tiltedUse X L g) (Upper.region G) T 0
  · rw [indicator_of_mem hx,indicator_of_mem (show w ∈ Wiener.restrictPath T ⁻¹'
        (Wiener.translate T (Wiener.drift L g) ⁻¹' pass X G T) from hs.mpr hx)]
    simp [mark]
  rw [indicator_of_notMem hx,indicator_of_notMem (show w ∉ Wiener.restrictPath T ⁻¹'
        (Wiener.translate T (Wiener.drift L g) ⁻¹' pass X G T) from mt hs.mp hx)]

def rate (T : ℝ) (g : E →L[ℝ] ℝ) := log (Upper.fullMass X G L g T) / T

omit [DecidableEq ι] in
theorem positive (hd : Joint.Geometry G γ) (ht : 0 ≤ T) (g : E →L[ℝ] ℝ) :
    0 < Upper.fullMass X G L g T :=
  Upper.full_pos X G L g hd.down hd.nn hd.compact.isClosed hd.pos hd.box ht

theorem upper_shape (hd : Joint.Geometry G γ) (ht : 0 < T) :
    ConcaveOn ℝ univ fun g => rate X G L T g - quadratic L g := by
  have hp (g) : 0 < sectionProb X G L T g := by
    have hh := positive X G L hd ht.le g
    rw [translate_mass X G L hd ht.le] at hh
    exact pos_of_mul_pos_right hh (exp_pos _).le
  have he (g) : rate X G L T g - quadratic L g = log (sectionProb X G L T g)/T := by
    rw [rate,translate_mass X G L hd ht.le,log_mul (exp_pos _).ne' (hp g).ne',log_exp]
    field_simp
    ring
  simp_rw [he]
  refine ⟨convex_univ,?_⟩
  intro g hg h hh a b ha hb hab
  have hl := (log_concave X G L hd ht.le hp).2 hg hh ha hb hab
  simp only [smul_eq_mul] at hl ⊢
  rw [←mul_div_assoc,←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right hl ht.le

end RenewableSelfRevision.Spill
