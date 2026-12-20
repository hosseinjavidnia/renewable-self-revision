import RenewableSelfRevision.Markov.Grid
import RenewableSelfRevision.Levy.Fourth

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset MeasureTheory Filter Topology
open scoped NNReal Classical

variable {S A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} {m : ℕ}

def observe (u : Fin m → Time T) (a : Fin m → E →L[ℝ] ℝ) (x : ℝ≥0 → E) :=
  ∑ j, a j (x (toTime (u j)))

def embedTime (T : ℝ) : C(Time T,ℝ≥0) :=
  ⟨toTime,continuous_subtype_val.subtype_mk _⟩

def restrictPath (T : ℝ) (w : C(ℝ≥0,E)) : C(Time T,E) := w.comp (embedTime T)

omit [InnerProductSpace ℝ E] in
theorem restrict_continuous : Continuous (restrictPath (E := E) T) :=
  by unfold restrictPath; fun_prop

variable (Q : Law S A) (M : S → A → E)

theorem sample_error {K B : ℝ} (hK : 0 ≤ K) (hk : ∀ i a, ‖M i a‖ ≤ K) (hB : 0 < B)
    (i : S) (v : List A) (u : Fin m → Time T) (a : Fin m → E →L[ℝ] ℝ) :
    |(∑ j, a j (Q.scaledPath M i T B v (u j))) - observe u a (Q.sample M i B v)| ≤
      (∑ j, ‖a j‖)*K*B⁻¹ := by
  rw [observe,← sum_sub_distrib,sum_mul,sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun j _ => ?_)
  rw [← map_sub,← Real.norm_eq_abs]
  refine le_trans ((a j).le_opNorm _) ?_
  have h := Q.line_floor hk hK i v (mul_nonneg (sq_nonneg B) (u j).property.1)
  simp only [scaledPath,sample,ContinuousMap.coe_mk,horizon,toTime,← smul_sub,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hB)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ B⁻¹))
    (norm_nonneg _)).trans_eq (by ring)

theorem phase_lipschitz (x y : ℝ) :
    ‖phase 1 x - phase 1 y‖ ≤ 2*|x-y| := by
  by_cases h : |x-y| ≤ 1
  · have e := phase_add 1 (x-y) y
    rw [sub_add_cancel] at e
    rw [e,← sub_one_mul,norm_mul,phase_unit,mul_one]
    have hn : ‖((1:ℝ):ℂ)*(((x-y:ℝ):ℂ)*Complex.I)‖ = |x-y| := by simp only [Complex.ofReal_one,one_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    rw [phase,← hn]
    exact Complex.norm_exp_sub_one_le (hn.trans_le h)
  · exact (norm_sub_le _ _).trans (by rw [phase_unit,phase_unit]; linarith)

theorem expect_norm (n : ℕ) (i : S) (f g : List A → ℂ) {δ : ℝ}
    (h : ∀ v, ‖f v-g v‖ ≤ δ) : ‖Q.expect n i f - Q.expect n i g‖ ≤ δ := by
  unfold expect
  rw [← sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ v ∈ histories A n, Q.weightPath i v * δ := by
      exact sum_le_sum fun v _ => by
        rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Q.weightPath_nn i v)]
        exact mul_le_mul_of_nonneg_left (h _) (Q.weightPath_nn i v)
    _ = _ := by rw [← sum_mul,totalPath,one_mul]

variable [Fintype S] (o : S) [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

theorem observe_limit (hm : ∀ i, Q.row M i = 0) (hT : 0 ≤ T)
    (i : S) (u : Fin m → Time T) (a : Fin m → E →L[ℝ] ℝ) :
    Tendsto (fun B : ℝ => Q.expect (horizon T B) i
        (fun v => phase 1 (observe u a (Q.sample M i B v)))) atTop
      (𝓝 (∫ p, Levy.pathPhase u a (restrictPath T p)
        ∂Wiener.law (Q.driver o M))) := by
  obtain ⟨t,g,n,ht,hz,htn,eq⟩ := grid_exists hT u a
  have he : (∫ p, Levy.pathPhase u a (restrictPath T p) ∂Wiener.law (Q.driver o M)) =
      (∫ p, Complex.exp ((Wiener.testSum t n g p:ℂ)*Complex.I) ∂Wiener.law (Q.driver o M)) := by
    refine integral_congr_ae ?_
    filter_upwards [Wiener.starts_zero (Q.driver o M)] with p hp
    change Complex.exp ((observe u a p:ℂ)*Complex.I) = _
    rw [observe,eq p hp]
    rfl
  rw [he]
  refine (Q.sampled_limit o M hm ht g n i).congr fun B => ?_
  dsimp only
  rw [← Q.full_horizon M ht hz g htn B i]
  refine Q.expect_congr fun v _ _ => ?_
  rw [observe,eq _ (Q.sample_zero M i B v),sample_score Q M ht hz]
  simp [phase,mul_assoc]

variable [MeasurableSpace C(Time T,E)] [BorelSpace C(Time T,E)]

def limitLaw : ProbabilityMeasure C(Time T,E) :=
  (Wiener.probability (Q.driver o M)).map restrict_continuous.measurable.aemeasurable

omit [CompleteSpace E] in
theorem limit_integral (u : Fin m → Time T) (a : Fin m → E →L[ℝ] ℝ) :
    (∫ f, Levy.pathPhase u a f ∂(Q.limitLaw (T := T) M o : Measure C(Time T,E))) =
    (∫ w, Levy.pathPhase u a (restrictPath T w) ∂Wiener.law (Q.driver o M)) := by
  have h : Continuous (Levy.pathPhase u a) := by
    unfold Levy.pathPhase
    fun_prop
  exact integral_map restrict_continuous.measurable.aemeasurable h.aestronglyMeasurable

theorem phase_limit (hm : ∀ i, Q.row M i = 0) (hT : 0 ≤ T)
    {K : ℝ} (hK : 0 ≤ K) (hk : ∀ i a, ‖M i a‖ ≤ K)
    (i : S) (u : Fin m → Time T) (a : Fin m → E →L[ℝ] ℝ) :
    Tendsto (fun B : ℝ => ∫ f, Levy.pathPhase u a f
      ∂(Q.sequenceLaw (T := T) M i B : Measure C(Time T,E))) atTop
      (𝓝 (∫ f, Levy.pathPhase u a f ∂(Q.limitLaw (T := T) M o : Measure C(Time T,E)))) := by
  rw [limit_integral]
  have ht := Q.observe_limit M o hm hT i u a
  have hb : Tendsto (fun B : ℝ => 2 * ((∑ j, ‖a j‖)*K*B⁻¹)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul ((∑ j, ‖a j‖)*K)).const_mul 2
  have herror : Tendsto (fun B : ℝ => (∫ f, Levy.pathPhase u a f
      ∂(Q.sequenceLaw (T := T) M i B : Measure C(Time T,E))) -
      Q.expect (horizon T B) i (fun v => phase 1 (observe u a (Q.sample M i B v)))) atTop
      (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [eventually_gt_atTop 0] with B hB
    rw [sequenceLaw,distribution_integral]
    apply Q.expect_norm
    intro v
    have hu := Q.sample_error M hK hk hB i v u a
    have hp := (phase_lipschitz _ _).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
    simpa only [phase,Complex.ofReal_one,one_mul,Levy.pathPhase] using hp
  simpa only [sub_add_cancel,zero_add] using herror.add ht

end RenewableSelfRevision.Markov.Law
