import RenewableSelfRevision.Verified.Population.Tape

/-! Uniform control of the entire potential tree by a depth estimate.
The stopped trajectory of a global process is never used as an input. -/
noncomputable section
namespace Population
open ProbabilityTheory MeasureTheory Filter Set Topology Real
open scoped ENNReal

def discount (x : Draw) : ℝ := exp (-3 * clock x)
@[fun_prop] theorem discount_meas : Measurable discount := by unfold discount; fun_prop

theorem discount_int : Integrable discount draw := by
  apply Integrable.of_bound discount_meas.aestronglyMeasurable 1
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,discount,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (le_max_right _ _))

theorem density {r : ℝ} (f : ℝ → ℝ) :
    (∫ x, f x ∂expMeasure r) = ∫ x, (exponentialPDF r x).toReal * f x := by
  change (∫ x, f x ∂volume.withDensity (exponentialPDF r)) = _
  apply integral_withDensity_eq_integral_toReal_smul (measurable_exponentialPDFReal r).ennreal_ofReal
  exact Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

theorem old_moment : (∫ x, discount x ∂draw) = 1/4 := by
  have hp : MeasurePreserving Prod.fst draw (expMeasure 1) := measurePreserving_fst
  let f := fun t : ℝ => exp (-3 * max t 0)
  have hf : Measurable f := by unfold f; fun_prop
  haveI := isProbabilityMeasure_expMeasure (r:=4) (by norm_num)
  calc
    _ = ∫ t, f t ∂expMeasure 1 := by
      conv_rhs => rw [← hp.map_eq,integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
      rfl
    _ = ∫ _ : ℝ, (1/4 : ℝ) ∂expMeasure 4 := by
      rw [density,density]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      dsimp only
      by_cases h : 0 ≤ x
      · rw [exponentialPDF_of_nonneg h,exponentialPDF_of_nonneg h,
          ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)]
        dsimp [f]
        rw [max_eq_left h,one_mul,one_mul,←exp_add,show -x+-3*x = -(4*x) by ring]
        ring
      · simp [exponentialPDF_of_neg (not_le.mp h)]
    _ = _ := by simp

/-- Discounted counts over all two-way continuations, including potential
vertices suppressed by the physical rule. -/
def score : ℕ → Tree → ℝ
  | 0, _ => 1
  | n+1, w => discount (root w) * (score n (sub false w) + score n (sub true w))

@[fun_prop] theorem score_meas (n : ℕ) : Measurable (score n) := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    rw [show score (n+1) = fun w => discount (root w) *
        (score n (sub false w) + score n (sub true w)) by rfl]
    fun_prop

theorem score_nn (n : ℕ) (w : Tree) : 0 ≤ score n w := by
  induction n generalizing w with
  | zero => simp [score]
  | succ n ih => exact mul_nonneg (exp_pos _).le (add_nonneg (ih _) (ih _))

set_option maxHeartbeats 800000 in
theorem avg (n : ℕ) : Integrable (score n) law ∧
    (∫ w, score n w ∂law) = (1/2:ℝ)^n := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    let F (w : Tree) := discount (root w)
    let G (w : Tree) := score n (sub false w) + score n (sub true w)
    have hp : MeasurePreserving root law draw := at_node []
    have hF : Integrable F law := hp.integrable_comp_of_integrable discount_int
    have hc (b : Bool) : Integrable (score n ∘ sub b) law :=
      (child b).integrable_comp_of_integrable ih.1
    have hG : Integrable G law := (hc false).add (hc true)
    have hind : IndepFun F G law :=
      parent.comp discount_meas (show Measurable (fun p : Tree × Tree => score n p.1 + score n p.2)
        from ((score_meas n).comp measurable_fst).add ((score_meas n).comp measurable_snd))
    have ev (b : Bool) : (∫ w, (score n ∘ sub b) w ∂law) = (1/2:ℝ)^n := by
      rw [← ih.2]
      conv_rhs => rw [← (child b).map_eq,integral_map (sub_meas b).aemeasurable
        (score_meas n).aestronglyMeasurable]
      rfl
    have ef : (∫ w, F w ∂law) = 1/4 := by
      rw [←old_moment]
      conv_rhs => rw [←hp.map_eq,integral_map root_meas.aemeasurable
        discount_meas.aestronglyMeasurable]
    refine ⟨hind.integrable_mul hF hG,?_⟩
    change (∫ w, (F*G) w ∂law) = _
    rw [hind.integral_mul_eq_mul_integral hF.1 hG.1,ef]
    have he : G = fun w => (score n ∘ sub false) w + (score n ∘ sub true) w := rfl
    rw [he,integral_add (hc false) (hc true),ev,ev,pow_succ]
    ring

def elapsed (w : Tree) : Node → ℝ
  | [] => 0
  | b::i => clock (root w) + elapsed (sub b w) i

theorem elapsed_nn (w : Tree) (i : Node) : 0 ≤ elapsed w i := by
  induction i generalizing w with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (le_max_right _ _) (ih _)

theorem score_ge (w : Tree) {i : Node} {n : ℕ} (h : n ≤ i.length) :
    exp (-3*elapsed w i) ≤ score n w := by
  induction n generalizing i w with
  | zero =>
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (elapsed_nn _ _))
  | succ n ih =>
    cases i with
    | nil => simp at h
    | cons b i =>
      rw [elapsed,mul_add,exp_add,score]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      apply (ih (sub b w) (i:=i) (by simpa using h)).trans
      cases b
      · exact le_add_of_nonneg_right (score_nn _ _)
      · exact le_add_of_nonneg_left (score_nn _ _)

def fast (n : ℕ) (T : ℝ) := {w : Tree | ∃ i : Node, n ≤ i.length ∧ elapsed w i ≤ T}

theorem early (n : ℕ) (T : ℝ) :
    law.real (fast n T) ≤ exp (3*T) * (1/2:ℝ)^n := by
  have he : fast n T ⊆ {w | exp (-3*T) ≤ score n w} := by
    rintro w ⟨i,hi,ht⟩
    exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left ht (by norm_num))).trans (score_ge w hi)
  have h := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (score_nn n))
    (avg n).1 (exp (-3*T))
  rw [(avg n).2,neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at h
  rw [neg_mul,exp_neg] at he
  exact (measureReal_mono he).trans h

theorem no_accumulation (T : ℝ) :
    ∀ᵐ w ∂law, {i | elapsed w i ≤ T}.Finite := by
  rw [ae_iff]
  apply (measureReal_eq_zero_iff).mp
  apply le_antisymm _ measureReal_nonneg
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).const_mul
    (exp (3*T))
  rw [mul_zero] at ht
  apply ge_of_tendsto' ht
  intro n
  apply le_trans _ (early n T)
  refine measureReal_mono ?_
  intro w h
  by_contra hn
  apply h
  refine (List.finite_length_lt Bool n).subset ?_
  intro i hi
  exact lt_of_not_ge (fun he => hn ⟨i,he,hi⟩)

theorem locally_finite : ∀ᵐ w ∂law, ∀ T : ℝ, {i | elapsed w i ≤ T}.Finite := by
  have h := ae_all_iff.mpr (fun n : ℕ => no_accumulation n)
  filter_upwards [h] with w hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  exact (hw n).subset (fun _ hi => le_trans hi hn.le)

end Population
