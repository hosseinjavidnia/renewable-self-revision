import RenewableSelfRevision.Spill.Cost
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real Coefficient LogConcave
open scoped NNReal Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T γ : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
open Wiener

def deficit (ht : 0 < T) (j : κ) (w : C(Time T,E)) :=
  reflectionAt 0 (project X T w) (lastTime ht.le) j

def regulator (ht : 0 < T) (j : κ) (w : C(Time T,E)) :=
  deficit X ht j w - port X j (w (lastTime ht.le))

theorem regulator_nonneg (ht : 0 < T) (j : κ) (w : C(Time T,E)) :
    0 ≤ regulator X ht j w := by
  have ha := ((reflected_le_iff (x := (0 : κ → ℝ) j)
    (a := project X T w (lastTime ht.le) j)
    (prefix_bounded (project X T w) (lastTime ht.le) j)).mp le_rfl).1
  rw [Pi.zero_apply,zero_add] at ha
  exact sub_nonneg.mpr ha

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable (hd : Joint.Geometry G γ) (ht : 0 < T)

include hd in
omit [DecidableEq ι] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem within (ht : 0 < T) (j : κ) :
    ∀ᵐ w ∂kept X G L T, deficit X ht j w ∈ Icc (0:ℝ) 1 := by
  filter_upwards [ae_restrict_mem (μ := window L T) (pass_m X G hd T)] with w hw
  have h := hw (lastTime ht.le)
  exact ⟨hd.nn _ h j,hd.cap _ h j⟩

include hd in
omit [DecidableEq ι] [CompleteSpace E] in
theorem bounded (ht : 0 < T) (j : κ) :
    Integrable (deficit X ht j) (kept X G L T) := by
  letI : IsFiniteMeasure (kept X G L T) := by unfold kept; infer_instance
  have h : Continuous (deficit X ht j) :=
    (reflection_lipschitz 0 (lastTime ht.le) j).continuous.comp (project_continuous X T)
  refine (integrable_const (1:ℝ)).mono' h.aestronglyMeasurable ?_
  filter_upwards [within X G L hd ht j] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
  exact hw.2

def observedSpill (j : κ) (t : ℝ) :=
  if ht : 0 < t then
    ((∫ w, regulator X ht j w ∂kept X G L t)/(kept X G L t).real univ)/t else 0

include hd in
omit [DecidableEq ι] in
theorem sandwich (ht : 0 < T) (j : κ) :
    observedSpill X G L j T ∈
      Icc (-finiteMean X G L (port X j) T) (-finiteMean X G L (port X j) T + 1/T) := by
  letI : IsFiniteMeasure (kept X G L T) := by unfold kept; infer_instance
  have hz : 0 < (kept X G L T).real univ := by
    rw [base_mass X G L hd ht]
    exact positive X G L hd ht.le 0
  have hl : 0 ≤ ∫ w, deficit X ht j w ∂kept X G L T :=
    integral_nonneg_of_ae ((within X G L hd ht j).mono (fun _ hw => hw.1))
  have hu := integral_mono_ae (bounded X G L hd ht j) (integrable_const (1:ℝ))
    ((within X G L hd ht j).mono (fun _ hw => hw.2))
  rw [integral_const,smul_eq_mul,mul_one] at hu
  unfold observedSpill finiteMean
  rw [dif_pos ht,dif_pos ht,response]
  simp only [regulator,integral_sub (bounded X G L hd ht j) (observed X G L ht (port X j)),
    sub_div]
  have h : (∫ w, deficit X ht j w ∂kept X G L T)/(kept X G L T).real univ/T ≤ 1/T :=
    div_le_div_of_nonneg_right ((div_le_iff₀ hz).mpr (by rwa [one_mul])) ht.le
  constructor <;> linarith [div_nonneg (div_nonneg hl hz.le) ht.le]

include hd in
theorem regulator_limit (j : κ) :
    Tendsto (observedSpill X G L j) atTop (𝓝 (spill X G L hd j)) := by
  have ha := (average X G L hd (port X j)).neg
  have hh := ha.add (tendsto_const_nhds.div_atTop (a := (1:ℝ)) tendsto_id)
  rw [add_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hh
    ((eventually_gt_atTop 0).mono fun _ ht => (sandwich X G L hd ht j).1)
    ((eventually_gt_atTop 0).mono fun _ ht => (sandwich X G L hd ht j).2)

include hd in
theorem spill_nonneg (j : κ) : 0 ≤ spill X G L hd j := by
  apply ge_of_tendsto (regulator_limit X G L hd j)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [observedSpill,dif_pos ht]
  exact div_nonneg (div_nonneg (integral_nonneg (regulator_nonneg X ht j))
    measureReal_nonneg) ht.le

end RenewableSelfRevision.Spill
