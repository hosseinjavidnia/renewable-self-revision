import RenewableSelfRevision.HistoricalFieldAudit.Average

/-! Continuous-time Markov factorization, covariance, and almost sure occupation at every start. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit.Skeleton
open MeasureTheory Filter Set Topology Real

variable {E A : Type*} [MeasurableSpace E] [MeasurableSpace A]
    {S : Skeleton E} {ν₀ : Measure E} [IsProbabilityMeasure ν₀]

theorem corr {δ ρ : ℝ} (h : Geometric S δ ρ) (ht : S.Limit ν₀)
    {f g : E → ℝ} (hf : Test f) (hg : Test g)
    (he : (∫ y, g y ∂ν₀) = ∫ y, f y ∂ν₀)
    (x : E) (ν : Measure E) [IsProbabilityMeasure ν] (hi : Integrable S.V ν)
    (hm : (∫ y, S.V y ∂ν) ≤ S.V x + S.K) {t : ℝ} :
    (∫ y, (f y - ∫ z, f z ∂ν₀) * (S.eval ⌊t⌋₊ g y - ∫ z, f z ∂ν₀) ∂ν) ≤
      ((2 + δ * (2*(S.V x + S.K)+S.K))/(2*ρ)) * exp (-(-log ρ)*t) := by
  let n := ⌊t⌋₊
  let b := ρ^n/2
  have hp := h.hp
  have hd := h.hd
  have hb : 0 ≤ b := by unfold b; positivity
  let H (y) := b * (2 + δ*(2*S.V y+S.K))
  have hi' : Integrable (fun y => 2 * S.V y + S.K) ν :=
    (hi.const_mul 2).add (integrable_const S.K)
  have hi'' : Integrable H ν :=
    ((integrable_const 2).add (hi'.const_mul δ)).const_mul b
  let L := ∫ z, f z ∂ν₀
  have hl := hf.bounds ν₀
  have hpoint (y) : |(f y - L) * (S.eval n g y - L)| ≤ H y := by
    have hu : |f y-L| ≤ 1 := by
      unfold L
      rw [abs_le]
      constructor <;> linarith [(hf.2 y).1,(hf.2 y).2,hl.1,hl.2]
    have hr := h.rate ht y hg n
    rw [he] at hr
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hu).trans hr
  have hme : Measurable (fun y => (f y - L)*(S.eval n g y - L)) :=
    (hf.1.sub measurable_const).mul ((S.test hg n).1.sub measurable_const)
  have h1 := hi''.mono' hme.aestronglyMeasurable (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]
    exact hpoint y)
  refine (integral_mono h1 hi'' (fun y => (le_abs_self _).trans (hpoint y))).trans ?_
  unfold H
  rw [integral_const_mul,integral_add (integrable_const 2) (hi'.const_mul δ),
    integral_const_mul,integral_add (hi.const_mul 2) (integrable_const _),
    integral_const_mul,integral_const,integral_const,measureReal_univ_eq_one,one_smul,one_smul]
  have hl' : log ρ < 0 := log_neg hp h.hu
  have ht' : ρ^n * ρ ≤ exp (log ρ*t) := by
    rw [← pow_succ,← exp_log hp,← exp_nat_mul,log_exp]
    apply exp_le_exp.mpr
    rw [mul_comm]
    exact mul_le_mul_of_nonpos_left (by simpa [n] using (Nat.lt_floor_add_one t).le) hl'.le
  have hv := S.Vp x
  have hk := S.Kp
  rw [neg_neg]
  calc
    _ ≤ b * (2 + δ*(2*(S.V x+S.K)+S.K)) := by gcongr
    _ = ((2 + δ*(2*(S.V x+S.K)+S.K))/(2*ρ))*(ρ^n*ρ) := by unfold b; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ht' (by positivity)

/-- Inputs are the ordinary Markov identities at a fixed start. The conditional two-time
moment uses the fractional step after the integer skeleton. -/
theorem ergodic {δ ρ : ℝ} (h : Geometric S δ ρ) (ht : S.Limit ν₀)
    (x : E) (ν : ℝ → Measure E) [∀ t, IsProbabilityMeasure (ν t)]
    (hi : ∀ t ≥ 0, Integrable S.V (ν t))
    (hm : ∀ t ≥ 0, (∫ y, S.V y ∂ν t) ≤ S.V x + S.K)
    (Q : ℝ → (E → ℝ) → E → ℝ)
    (hq : ∀ t ≥ 0, ∀ g, Test g → Test (Q t g))
    (hQ : ∀ t ≥ 0, ∀ g, Test g → ∀ n y, S.eval n (Q t g) y = Q t (S.eval n g) y)
    (he : ∀ t ≥ 0, ∀ g, Test g → Q t g x = ∫ y, g y ∂ν t)
    {μ : Measure A} [IsProbabilityMeasure μ] {F : A → ℝ → ℝ} (hF : Test (Function.uncurry F))
    {f : E → ℝ} (hf : Test f)
    (hmarkov : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ L,
      (∫ ω, (F ω s-L)*(F ω t-L) ∂μ) =
      (∫ y, (f y-L)*(S.eval ⌊t-s⌋₊ (Q (t-s-⌊t-s⌋₊) f) y - L) ∂ν s)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => occupation F ω t / t) atTop (𝓝 (∫ y, f y ∂ν₀)) := by
  have hp := h.hp
  have hd := h.hd
  have hv := S.Vp x
  have hk := S.Kp
  apply occupation_limit hF (C:=(2 + δ*(2*(S.V x + S.K)+S.K))/(2*ρ))
    (by positivity) (neg_pos.mpr (log_neg hp h.hu)) (hf.bounds ν₀)
  intro s t hs hst
  have hu := sub_nonneg.mpr (Nat.floor_le (sub_nonneg.mpr hst))
  have hstat := ht.commuting x _ (hq _ hu) (hQ _ hu) _ (he _ hu) hf
  rw [hmarkov s t hs hst]
  exact corr h ht hf (hq _ hu _ hf) hstat x (ν s) (hi s hs) (hm s hs)

end RenewableSelfRevision.HistoricalFieldAudit.Skeleton
