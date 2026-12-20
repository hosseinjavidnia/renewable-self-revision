import RenewableSelfRevision.Spill.Jensen
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real Coefficient LogConcave
open scoped NNReal Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T γ : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable (hd : Joint.Geometry G γ) (ht : 0 < T)
open Wiener

def kept (T : ℝ) := (window L T).restrict (pass X G T)

omit [CompleteSpace E] [DecidableEq ι] in
theorem observed (ht : 0 < T) (g : E →L[ℝ] ℝ) :
    Integrable (fun w => g (w (lastTime ht.le))) (kept X G L T) := by
  apply two_sided
  · exact g.continuous.measurable.comp (window_eval _)
  · exact (terminal_integrable L ht.le g).restrict
  exact (terminal_integrable L ht.le (-g)).restrict

def response (ht : 0 < T) (g : E →L[ℝ] ℝ) :=
  ((∫ w, g (w (lastTime ht.le)) ∂kept X G L T) / (kept X G L T).real univ) / T

omit [CompleteSpace E] [DecidableEq ι] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem rescale (ht : 0 < T) (g : E →L[ℝ] ℝ) (u : ℝ) :
    response X G L ht (u • g) = u * response X G L ht g := by
  simp only [response,ContinuousLinearMap.smul_apply,smul_eq_mul,integral_const_mul,
    mul_div_assoc]

omit [CompleteSpace E] [DecidableEq ι] in
theorem add_price (ht : 0 < T) (g h : E →L[ℝ] ℝ) :
    response X G L ht (g+h) = response X G L ht g + response X G L ht h := by
  simp only [response,ContinuousLinearMap.add_apply]
  rw [integral_add (observed X G L ht g) (observed X G L ht h),add_div,add_div]

include hd ht in
omit [DecidableEq ι] [CompleteSpace E] in
theorem base_mass :
    (kept X G L T).real univ = Upper.fullMass X G L 0 T := by
  rw [Upper.full_eq X G L 0 ht.le hd.compact.isClosed,Upper.brownianMass]
  change _ = ∫ w, terminalWeight ht.le 0 w ∂kept X G L T
  simp [terminalWeight]

include hd ht in
omit [DecidableEq ι] in
theorem supporting (g : E →L[ℝ] ℝ) :
    response X G L ht g ≤ rate X G L T g - rate X G L T 0 := by
  let f (w : C(Time T,E)) := g (w (lastTime ht.le))
  have ha := positive X G L hd ht.le g
  have he : (∫ w, exp (f w) ∂kept X G L T) = Upper.fullMass X G L g T :=
    (Upper.full_eq X G L g ht.le hd.compact.isClosed).symm
  have hu := base_mass X G L hd ht
  have hz : 0 < (kept X G L T).real univ := hu.symm ▸ positive X G L hd ht.le 0
  letI : IsFiniteMeasure (kept X G L T) := by unfold kept; infer_instance
  have hh := tangent (kept X G L T) f (observed X G L ht g)
    (terminal_integrable L ht.le g).restrict hz (ha.trans_eq he.symm)
  rw [he] at hh
  rw [rate,rate,←sub_div,←hu]
  exact div_le_div_of_nonneg_right hh ht.le

end RenewableSelfRevision.Spill
