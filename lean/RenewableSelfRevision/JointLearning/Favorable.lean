import RenewableSelfRevision.JointLearning.Branches
import RenewableSelfRevision.Learning.Precision
import RenewableSelfRevision.Predictor.Race

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning RenewableSelfRevision.Response MeasureTheory ProbabilityTheory
open RenewableSelfRevision.Response.Assay
variable {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} {F : Filtration ℕ m} [IsProbabilityMeasure μ]
    {τ α δ n : ℝ}

theorem all_success (hτ : 0 < τ) (hα : 0 < α) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hp : 0 ≤ n)
    (hn : 32/(3*δ^2)*(log (2/α)+log (1/(half τ).real (band δ))) ≤ n) :
    2/α ≤ formula τ n n ∧ ∃ q : ℚ, 1/α < (q:ℝ) ∧ (q:ℝ) < formula τ n n := by
  letI := half_probability hτ
  have hi : Integrable (evidence n n) (half τ) := by
    refine Integrable.of_bound (C:=exp (n/2)) ?_ ?_
    · unfold evidence;fun_prop
    filter_upwards with z
    rw [Real.norm_eq_abs,evidence,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr (by nlinarith [mul_nonneg hp (sq_nonneg (z-1))])
  have hs : n*δ/2 ≤ n := by linarith [mul_le_of_le_one_right hp hδ.2]
  have hb : 2/α ≤ formula τ n n := by
    rw [←integrated hτ hp]
    refine (mix_threshold _ hδ.1 hα (band_pos hτ hδ.1) hn).trans ?_
    refine le_trans ?_ (setIntegral_le_integral (s:=band δ)
      hi (Eventually.of_forall fun _ => (exp_pos _).le))
    have hh := setIntegral_mono_on (integrable_const
      (μ:=(half τ).restrict (band δ)) (exp (3*n*δ^2/32))) hi.integrableOn
        measurableSet_Icc (fun z hz => evidence_lower hδ.1 hp hs hz)
    simpa [setIntegral_const] using hh
  exact ⟨hb,exists_rat_btwn ((div_lt_div_of_pos_right (by norm_num : (1:ℝ)<2)
    hα).trans_le hb)⟩

theorem sufficient_new {a b L H : ℝ} (ha : a ∈ Ioc (0:ℝ) 1)
    (hb : 0 < b) (hh : 0 < H) (hl : L < H) (hu : H ≤ 1) :
    let r := ((1-H)+(1-L))/2
    1-H < r ∧ r < 1-L ∧
    ∀ᶠ k : ℕ in atTop, 0 < k ∧ 0 < 1 - radius a k ∧ rad b k < r := by
  intro r
  have h : 0 < r := by unfold r;linarith
  refine ⟨by unfold r;linarith,by unfold r;linarith,?_⟩
  filter_upwards [eventually_gt_atTop 0,(radius_tends ha.1 ha.2).eventually
    (gt_mem_nhds (half_pos hh)),(rad_zero hb).eventually (gt_mem_nhds h)] with k hk he h'
  exact ⟨hk,by linarith,h'⟩

theorem diagnostic_marks {H L C h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (hl : 0 < L) (hr : L < H) (hc : C ∈ Ioc (0:ℝ) 1) (m k : ℕ) :
    let A := C*repair H h t
    let B := C*repair L h t
    let ζ := min A (1-B)
    A-B ∈ Ioc (0:ℝ) 1 ∧ 0 < ζ ∧
    0 < ζ^(2*m+2*k) ∧ ζ^(2*m+2*k) ≤ (A*(1-B))^m*A^k*A^k := by
  intro A B ζ
  have he : B < A := mul_lt_mul_of_pos_left
    (repair_strict hl.le hh.le ht hr) hc.1
  have hB := mul_pos hc.1 (Predictor.repair_range hl hh.le ht).1
  have hA := hB.trans he
  have h1 : A < 1 := (mul_le_of_le_one_left
    (Predictor.repair_range (hl.trans hr) hh.le ht).1.le hc.2).trans_lt
      (Predictor.repair_range (hl.trans hr) hh.le ht).2
  have hp := sub_pos.mpr (he.trans h1)
  have hz : 0 < ζ := lt_min hA hp
  refine ⟨⟨sub_pos.mpr he,by linarith⟩,hz,by positivity,?_⟩
  have ha : ζ ≤ A := min_le_left ..
  have hb : ζ ≤ 1-B := min_le_right ..
  rw [pow_add,pow_mul,sq,show 2*k=k+k by omega,pow_add,←mul_assoc]
  gcongr

end RenewableSelfRevision.JointLearning

