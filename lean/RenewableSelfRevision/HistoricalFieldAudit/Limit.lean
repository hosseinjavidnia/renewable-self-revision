import RenewableSelfRevision.HistoricalFieldAudit.Skeleton

/-! Construction of the limiting probability and all-start mixing. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit.Skeleton
open MeasureTheory Filter Set Topology

variable {E : Type*} [MeasurableSpace E] {S : Skeleton E}

structure Geometric (S : Skeleton E) (δ ρ : ℝ) : Prop where
  hd : 0 < δ
  hp : 0 < ρ
  hu : ρ < 1
  bound : ∀ f, Test f → ∀ n x z,
    |S.eval n f x - S.eval n f z| ≤ ρ^n / 2 * (2 + δ*(S.V x + S.V z))

namespace Geometric
variable {δ ρ : ℝ} (h : Geometric S δ ρ)
include h

theorem cauchy (x : E) {f} (hf : Test f) (n k : ℕ) :
    |S.eval n f x - S.eval (k+n) f x| ≤ ρ^n / 2 * (2 + δ*(2*S.V x + S.K)) := by
  let μ := S.P k x
  let a := ρ^n / 2
  have ha : 0 ≤ a := div_nonneg (pow_nonneg h.hp.le _) (by norm_num)
  have he : S.eval n f x - S.eval (k+n) f x =
      ∫ z, S.eval n f x - S.eval n f z ∂μ := by
    rw [integral_sub (integrable_const _) ((S.test hf n).int μ),integral_const,
      measureReal_univ_eq_one,one_smul,eval,eval,S.semigroup f hf k n]
    rfl
  let g (z) := a * (2 + δ*(S.V x + S.V z))
  have hi : Integrable g μ := (((integrable_const 2).add
    (((integrable_const (S.V x)).add (S.finite k x)).const_mul δ)).const_mul a)
  have h1 := (integrable_const (S.eval n f x)).sub ((S.test hf n).int μ)
  rw [he]
  refine abs_integral_le_integral_abs.trans ((integral_mono h1.abs hi
    (fun z => h.bound f hf n x z)).trans ?_)
  unfold g
  have hi' : Integrable (fun z => δ*(S.V x + S.V z)) μ :=
    ((integrable_const (S.V x)).add (S.finite k x)).const_mul δ
  rw [integral_const_mul,integral_add (integrable_const _) hi',integral_const_mul,
    integral_add (integrable_const _) (S.finite k x),integral_const,integral_const,
    measureReal_univ_eq_one,one_smul,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (show S.V x + S.eval k S.V x ≤ 2*S.V x + S.K by linarith [S.uniform_moment x k]) h.hd.le) _) ha

theorem converge (x : E) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ ∀ z f M, Test f M →
      Tendsto (fun n => S.eval n f z) atTop (𝓝 (∫ y, f y ∂π)) := by
  let d (n : ℕ) := ρ^n / 2 * (2 + δ*(2*S.V x + S.K))
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h.hp.le h.hu).div_const 2).mul_const
      (2 + δ*(2*S.V x + S.K))
  have hset (A) (hA : MeasurableSet A) (n k : ℕ) (hn : n ≤ k) :
      |(S.P n x).real A - (S.P k x).real A| ≤ d n := by
    simpa only [eval,integral_indicator_one hA, Nat.sub_add_cancel hn] using
      h.cauchy x (Test.ind hA) n (k-n)
  obtain ⟨π,hπ,hm⟩ := probability_limit (p:=fun n => S.P n x) hd hset
  refine ⟨π,hπ,fun z f M hf => integral_limit (p:=fun n => S.P n z) hf ?_⟩
  intro A hA
  have hd' : Tendsto (fun n : ℕ => ρ^n / 2 * (2 + δ*(S.V z + S.V x))) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h.hp.le h.hu).div_const 2).mul_const
      (2 + δ*(S.V z + S.V x))
  have hs : Tendsto (fun n => (S.P n z).real A - (S.P n x).real A) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hd'
    simpa only [Real.norm_eq_abs,eval,integral_indicator_one hA] using
      h.bound _ (Test.ind hA) n z x
  simpa only [sub_add_cancel,zero_add] using hs.add (hm A hA)

theorem rate {π : Measure E}
    (ht : ∀ z f M, Test f M → Tendsto (fun n => S.eval n f z) atTop (𝓝 (∫ y, f y ∂π)))
    (x : E) {f} (hf : Test f) (n : ℕ) :
    |S.eval n f x - (∫ y, f y ∂π)| ≤ ρ^n / 2 * (2 + δ*(2*S.V x + S.K)) := by
  have hl := (ht x f 1 hf).comp (tendsto_add_atTop_nat n)
  exact le_of_tendsto ((tendsto_const_nhds.sub hl).abs)
    (Eventually.of_forall fun k => h.cauchy x hf n k)

end Geometric
end RenewableSelfRevision.HistoricalFieldAudit.Skeleton
