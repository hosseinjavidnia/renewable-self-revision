import RenewableSelfRevision.Nonlinear.Sampled

/-! Exact finite recursions and their single-increment comparison. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
  {K : ℝ≥0} {b c : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) (h : ℝ≥0) {x : κ → ℝ}

theorem sampled_measurable (hb : Continuous b) (hG : IsClosed G) (n : ℕ) :
    Measurable (sampled D h b G n) := by
  let A := {p : (κ → ℝ) × FullPath κ | ∀ i ≤ n, run h b p.1 p.2 i ∈ G}
  have ha : IsClosed A := by
    simp only [A,setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ => hG.preimage (run_cont _ hb i)
  let f (x : κ → ℝ) (w : FullPath κ) := A.indicator (1 : (κ → ℝ) × FullPath κ → ℝ) (x,w)
  have hf : StronglyMeasurable (Function.uncurry f) :=
    (measurable_const.indicator ha.measurableSet).stronglyMeasurable
  have he (x : κ → ℝ) : sampled D h b G n x = ∫ w, f x w ∂law D := by
    rw [sampled,← integral_indicator_one (survives_closed h x hb hG n).measurableSet]
    rfl
  simp_rw [funext he]
  exact hf.integral_prod_right.measurable

theorem sampled_step (hb : Continuous b) (hG : IsClosed G) (hx : x ∈ G) (n : ℕ) :
    sampled D h b G (n+1) x =
      ∫ w, sampled D h b G n (step b h (w h) x) ∂law D := by
  have he := (survives_closed h x hb hG (n+1)).measurableSet
  rw [sampled,← integral_indicator_one he,Coefficient.splice_integral D (h:ℝ) (f:=(survives h b G (n+1) x).indicator 1)
    ((integrable_const _).indicator he),Real.toNNReal_coe]
  apply integral_congr_ae
  filter_upwards [starts_zero D] with w hw
  rw [sampled,← integral_indicator_one (survives_closed h _ hb hG n).measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  simp only [indicator,survives_splice,hx,true_and,hw,sub_zero,Pi.one_apply]

theorem sampled_integrable (hb : Continuous b) (hG : IsClosed G) (x : κ → ℝ) (n : ℕ) :
    Integrable (fun w => sampled D h b G n (step b h (w h) x)) (law D) := by
  have hf : Measurable (fun w : FullPath κ => step b h (w h) x) :=
    (step_cont h hb).measurable.comp ((eval_measurable _).prodMk measurable_const)
  refine Integrable.mono' (integrable_const (1:ℝ))
    ((sampled_measurable D h hb hG n).comp hf).aestronglyMeasurable
    (Eventually.of_forall fun _ => ?_)
  rw [Real.norm_of_nonneg (sampled_unit ..).1]
  exact (sampled_unit ..).2

variable [DecidableEq ι] {p q : ℝ}

theorem sampled_holder (hpq : p.HolderConjugate q) (hb : Continuous b)
    (hG : IsClosed G) (hx : x ∈ G) (n : ℕ)
    (g : (κ → ℝ) →L[ℝ] ℝ) (hg : drift D g = b x-c x) :
    sampled D h b G (n+1) x ≤
      exp ((p-1)*(h:ℝ)*(energy D g:ℝ)/2) *
        (∫ w, (sampled D h b G n (step c h (w h) x))^q ∂law D)^(1/q) := by
  let f (u : κ → ℝ) := sampled D h b G n (step c h u x)
  have hf : Measurable f := (sampled_measurable D h hb hG n).comp
    (show Continuous (fun u => step c h u x) by
      refine continuous_pi fun i => ?_
      simp only [step_apply]
      fun_prop).measurable
  have he := holder_eval D h g hpq hf (fun _ => sampled_unit ..)
  rw [sampled_step D h hb hG hx]
  refine Eq.trans_le ?_ he
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only [f]
  rw [hg,step,step,smul_sub]
  congr 2
  abel

end RenewableSelfRevision.Nonlinear
