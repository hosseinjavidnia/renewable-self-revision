import RenewableSelfRevision.WitnessAudit.Boundary
import RenewableSelfRevision.Learning.Difference
noncomputable section
namespace RenewableSelfRevision.WitnessAudit.Reflection
open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped ENNReal NNReal
variable {L x d b : ℝ} {f : ℝ → ℝ}

theorem continuous_face (hL : 0 < L) : Continuous (face hL) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have h := local_step hL (bound hL y) (b:=0) (by simp)
  have he : ∀ᶠ z : ℝ in 𝓝 y, dist (face hL z) (face hL y) = dist z y := by
    rcases project hL y with hp|hp
    · have ht : Tendsto (fun z : ℝ => z-y) (𝓝 y) (𝓝 0) := by
        simpa using (tendsto_id (x:=𝓝 y)).sub_const y
      filter_upwards [ht.eventually h] with z hz
      have hh := hp (z-y)
      rw [add_sub_cancel] at hh
      rw [dist_eq,dist_eq,hh]
      exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hz.1
    have ht : Tendsto (fun z : ℝ => -(z-y)) (𝓝 y) (𝓝 0) := by
      simpa using ((tendsto_id (x:=𝓝 y)).sub_const y).neg
    filter_upwards [ht.eventually h] with z hz
    have hh := hp (z-y)
    rw [add_sub_cancel,sub_eq_add_neg (face hL y)] at hh
    rw [dist_eq,dist_eq,hh]
    exact ((sq_eq_sq_iff_abs_eq_abs _ _).mp hz.1).trans (abs_neg _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [he,Metric.ball_mem_nhds y hε] with z hz he'
  rw [hz]; exact he'

def slope (f : ℝ → ℝ) (L x : ℝ) := iteratedDerivWithin 1 f (Icc 0 L) x
def half (f : ℝ → ℝ) (L x : ℝ) := iteratedDerivWithin 2 f (Icc 0 L) x / 2
def rest (hL : 0 < L) (f : ℝ → ℝ) (x d : ℝ) :=
  (f (face hL (x+d)) - (f x + slope f L x*d + half f L x*d^2))/d^2

theorem limit (hL : 0 < L) (hx : x ∈ Icc 0 L)
    (hf : ContDiffOn ℝ 2 f (Icc 0 L)) (hz : x = 0 ∨ x = L → slope f L x = 0) :
    Tendsto (rest hL f x) (𝓝 0) (𝓝 0) := by
  have ht := Real.taylor_tendsto (n:=2) (convex_Icc 0 L) hx hf
  have hu : Tendsto (fun d => face hL (x+d)) (𝓝 0) (𝓝[Icc 0 L] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun _ => bound hL _⟩
    have hc : Continuous (fun d => face hL (x+d)) :=
      (continuous_face hL).comp (continuous_const.add continuous_id)
    simpa [ContinuousAt,fixed hL hx] using hc.continuousAt (x:=0)
  refine (ht.comp hu).congr' ?_
  filter_upwards [local_step hL hx hz] with d hd
  dsimp only [Function.comp_apply,rest]
  have he (y : ℝ) : taylorWithinEval f 2 (Icc 0 L) x y =
      f x + slope f L x*(y-x) + half f L x*(y-x)^2 := by
    rw [taylorWithinEval_succ f 1,taylorWithinEval_succ f 0,taylor_within_zero_eval]
    norm_num [slope,half,Nat.factorial,smul_eq_mul]
    ring
  rw [he,hd.1,hd.2]

theorem bounded (hL : 0 < L) (hx : x ∈ Icc 0 L)
    (hf : ContDiffOn ℝ 2 f (Icc 0 L)) (hz : x = 0 ∨ x = L → slope f L x = 0) :
    ∃ C : ℝ, ∀ d, |rest hL f x d| ≤ C := by
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp (limit hL hx hf hz) 1 one_pos)
  simp only [dist_eq,sub_zero] at hd
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm x hx)
  refine ⟨max 1 ((M+|f x|)/δ^2 + |slope f L x|/δ + |half f L x|),fun d => ?_⟩
  rcases lt_or_ge |d| δ with hh|hh
  · exact (hd hh).le.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  have h0 := hδ.trans_le hh
  have hw : |f (face hL (x+d))| ≤ M := hm _ (bound hL _)
  rw [rest,abs_div,abs_pow,div_le_iff₀ (by positivity)]
  have he : |f (face hL (x+d)) - (f x + slope f L x*d + half f L x*d^2)| ≤
      M+|f x| + |slope f L x| * |d| + |half f L x| * |d|^2 := by
    refine (abs_sub _ _).trans ?_
    have h := abs_add_le (f x + slope f L x*d) (half f L x*d^2)
    have h' := abs_add_le (f x) (slope f L x*d)
    rw [abs_mul,abs_pow] at h
    rw [abs_mul] at h'
    linarith
  apply he.trans
  rw [add_mul,add_mul]
  have ht := div_mul_cancel₀ (M+|f x|) (pow_ne_zero 2 hδ.ne')
  have hs := div_mul_cancel₀ |slope f L x| hδ.ne'
  have hu : (M+|f x|) / δ^2 * δ^2 ≤ (M+|f x|)/δ^2 * |d|^2 := by gcongr
  have hv : |slope f L x|/δ * (δ* |d|) ≤ |slope f L x|/δ * (|d| * |d|) := by gcongr
  rw [←mul_assoc,hs,←pow_two] at hv
  linarith
end RenewableSelfRevision.WitnessAudit.Reflection
