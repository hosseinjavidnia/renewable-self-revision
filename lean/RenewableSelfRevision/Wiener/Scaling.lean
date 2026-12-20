import RenewableSelfRevision.Wiener.Splice

noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open scoped NNReal MeasureTheory
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def speed (a : ℝ≥0) (w : C(ℝ≥0,E)) : C(ℝ≥0,E) := ⟨fun t => w (a*t),by fun_prop⟩
def amplify (r : ℝ) (w : C(ℝ≥0,E)) : C(ℝ≥0,E) := ⟨fun t => r • w t,by fun_prop⟩
def combine (x y : C(ℝ≥0,E)) : C(ℝ≥0,E) := x+y

theorem energy_smul [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ) (r : ℝ) :
    (energy (r • L) g:ℝ) = r^2*(energy L g:ℝ) := by
  simp [energy_real, Finset.mul_sum,mul_pow]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (L : (ι → ℝ) →L[ℝ] E)

omit [NormedSpace ℝ E] in
@[fun_prop] theorem speed_measurable (a : ℝ≥0) : Measurable (speed (E:=E) a) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun _ => eval_measurable _

@[fun_prop] theorem amplify_measurable (r : ℝ) : Measurable (amplify (E:=E) r) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun _ =>
    measurable_const.smul (eval_measurable _)

theorem amplify_law (r : ℝ) :
    MeasurePreserving (amplify r) (law L) (law (r • L)) := by
  refine ⟨amplify_measurable r,?_⟩
  rw [law,Measure.map_map (amplify_measurable _) (path_measurable L)]
  rfl

variable [CompleteSpace E]

theorem steps_speed (a δ : ℝ≥0) :
    stepLaw L (a*δ) = stepLaw (Real.sqrt a • L) δ := by
  classical
  apply Measure.ext_of_charFunDual
  funext g
  rw [step_char,step_char,energy_smul,Real.sq_sqrt a.coe_nonneg]
  push_cast
  congr 1
  ring

theorem speed_law (a : ℝ≥0) :
    MeasurePreserving (speed a) (law L) (law (Real.sqrt a • L)) := by
  apply identify _ (speed_measurable a)
  · filter_upwards [starts_zero L] with w hw
    simp [speed,hw]
  intro t ht n
  let r (k : ℕ) := a*t k
  have hr : Monotone r := fun _ _ h => mul_le_mul_of_nonneg_left (ht h) (zero_le _)
  have e : deltas t n ∘ (speed a : C(ℝ≥0,E) → _) = deltas r n := rfl
  rw [e,(joint_law L hr n).map_eq]
  refine congrArg Measure.pi (funext fun k => ?_)
  rw [← steps_speed]
  simp [r,dt,mul_tsub]

theorem rescale_law {a : ℝ≥0} (ha : 0 < a) :
    MeasurePreserving (amplify ((Real.sqrt a)⁻¹) ∘ speed a) (law L) (law L) := by
  have h := (amplify_law (Real.sqrt a • L) (Real.sqrt a)⁻¹).comp (speed_law L a)
  rw [inv_smul_smul₀ (Real.sqrt_pos.mpr (by exact_mod_cast ha)).ne'] at h
  exact h

theorem weighted_steps_add {κ : Type*} [Fintype κ] {r s : ℝ} (h : r^2+s^2=1)
    (a : κ → ℝ≥0) :
    (Measure.pi fun k => stepLaw (r • L) (a k)) ∗
      (Measure.pi fun k => stepLaw (s • L) (a k)) =
    Measure.pi (fun k => stepLaw L (a k)) := by
  classical
  apply Measure.ext_of_charFunDual
  funext g
  rw [charFunDual_conv,charFunDual_pi,charFunDual_pi,charFunDual_pi,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [step_char,step_char,step_char,energy_smul,energy_smul,← Complex.exp_add]
  push_cast
  have h' : (r:ℂ)^2+(s:ℂ)^2=1 := by exact_mod_cast h
  congr 1
  linear_combination (-((a k:ℝ):ℂ) * (energy L
    (g.comp (ContinuousLinearMap.single ℝ (fun _ : κ => E) k)):ℝ) / 2) * h'

def mix (r s : ℝ) (p : C(ℝ≥0,E) × C(ℝ≥0,E)) : C(ℝ≥0,E) :=
  amplify r p.1 + amplify s p.2

omit [CompleteSpace E] in
@[fun_prop] theorem mix_measurable (r s : ℝ) : Measurable (mix (E:=E) r s) :=
  (ContinuousMap.measurable_iff_eval _).mpr fun t =>
    (measurable_const.smul ((eval_measurable t).comp measurable_fst)).add
      (measurable_const.smul ((eval_measurable t).comp measurable_snd))

theorem mix_law {r s : ℝ} (h : r^2+s^2=1) :
    MeasurePreserving (mix r s) ((law L).prod (law L)) (law L) := by
  apply identify L (mix_measurable r s)
  · have x : ∀ᵐ p ∂(law L).prod (law L), p.1 0 = 0 :=
      measurePreserving_fst.quasiMeasurePreserving.ae (starts_zero L)
    have y : ∀ᵐ p ∂(law L).prod (law L), p.2 0 = 0 :=
      measurePreserving_snd.quasiMeasurePreserving.ae (starts_zero L)
    filter_upwards [x,y] with p hx hy
    simp [mix,amplify,hx,hy]
  intro t ht n
  let f (z : ℝ) := deltas (E:=E) t n ∘ amplify z
  have mf (z : ℝ) : Measurable (f z) := (deltas_measurable ..).comp (amplify_measurable z)
  have ef (z : ℝ) : (law L).map (f z) =
      Measure.pi (fun k : Fin n => stepLaw (z • L) (dt t k.val)) := by
    unfold f
    rw [← Measure.map_map (deltas_measurable ..) (amplify_measurable _),
      (amplify_law L z).map_eq,(joint_law _ ht n).map_eq]
  have e : ((law L).prod (law L)).map (deltas t n ∘ mix r s) =
      (law L).map (f r) ∗ (law L).map (f s) := by
    rw [Measure.conv,Measure.map_prod_map _ _ (mf r) (mf s),
      Measure.map_map (by fun_prop) ((mf r).prodMap (mf s))]
    apply congrArg (fun g => ((law L).prod (law L)).map g)
    funext p k
    simp [deltas,mix,f]
    abel
  rw [e,ef r,ef s,weighted_steps_add L h]

end RenewableSelfRevision.Wiener
