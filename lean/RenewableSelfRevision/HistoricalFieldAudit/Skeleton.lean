import RenewableSelfRevision.HistoricalFieldAudit.Common

/-! Discrete Markov semigroup with a finite-start moment, drift, and a common component. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open MeasureTheory Filter Set Topology
open HistoricalDynamics.Feedback

structure Skeleton (E : Type*) [MeasurableSpace E] where
  P : ℕ → E → Measure E
  V : E → ℝ
  q : ℝ
  K : ℝ
  R : ℝ
  τ : Measure E
  prob : ∀ n x, IsProbabilityMeasure (P n x)
  start : ∀ x, P 0 x = Measure.dirac x
  meas : ∀ f, Test f → ∀ n, Measurable (fun x => ∫ y, f y ∂P n x)
  semigroup : ∀ f, Test f → ∀ n k x,
    (∫ y, f y ∂P (n+k) x) = ∫ y, (∫ z, f z ∂P k y) ∂P n x
  Vm : Measurable V
  Vp : ∀ x, 0 ≤ V x
  finite : ∀ n x, Integrable V (P n x)
  moment : ∀ n x, (∫ y, V y ∂P (n+1) x) = ∫ y, (∫ z, V z ∂P 1 y) ∂P n x
  qp : 0 ≤ q
  qu : q < 1
  Kp : 0 ≤ K
  Rp : 2*K < R
  drift : ∀ x, (∫ y, V y ∂P 1 x) ≤ q * V x + (1-q)*K
  Tf : IsFiniteMeasure τ
  Tp : 0 < τ.real univ
  minor : ∀ x, V x ≤ R → τ ≤ P 1 x

namespace Skeleton
variable {E : Type*} [MeasurableSpace E] (S : Skeleton E)

attribute [instance] prob Tf

def eval (n : ℕ) (f : E → ℝ) (x : E) := ∫ y, f y ∂S.P n x

@[simp] theorem eval_zero (f : E → ℝ) (hf : Measurable f) (x : E) : S.eval 0 f x = f x := by
  rw [eval,S.start,integral_dirac' f x hf.stronglyMeasurable]

theorem test {f : E → ℝ} (hf : Test f) (n) : Test (S.eval n f) :=
  ⟨S.meas f hf n,fun x => hf.bounds (S.P n x)⟩

theorem moment_step (x : E) (n : ℕ) :
    S.eval (n+1) S.V x ≤ S.q * S.eval n S.V x + (1-S.q)*S.K := by
  unfold eval
  rw [S.moment]
  have hi := ((S.finite n x).const_mul S.q).add (integrable_const ((1-S.q)*S.K))
  let g (y : E) := S.q * S.V y + (1-S.q)*S.K
  have he : (∫ y, g y ∂S.P n x) = S.q * (∫ y, S.V y ∂S.P n x) + (1-S.q)*S.K := by
    unfold g
    rw [integral_add ((S.finite n x).const_mul S.q) (integrable_const _),
      integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  rw [← he]
  by_cases h : Integrable (fun y => ∫ z, S.V z ∂S.P 1 y) (S.P n x)
  · exact integral_mono h hi S.drift
  rw [integral_undef h]
  exact integral_nonneg (fun y => (integral_nonneg S.Vp).trans (S.drift y))

theorem moment_bound (x : E) (n : ℕ) :
    S.eval n S.V x ≤ S.q^n * S.V x + S.K := by
  simpa only [S.eval_zero S.V S.Vm] using
    (momentDecay S.qp S.qu (fun n => S.eval n S.V x) S.Kp (S.moment_step x)).1 n

theorem uniform_moment (x : E) (n : ℕ) :
    S.eval n S.V x ≤ S.V x + S.K := by
  exact (S.moment_bound x n).trans (add_le_add_right
    (mul_le_of_le_one_left (S.Vp x) (pow_le_one₀ S.qp S.qu.le)) _)

theorem mixing :
    ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ f, Test f → ∀ n x z,
    |S.eval n f x - S.eval n f z| ≤ ρ^n / 2 * (2 + δ*(S.V x + S.V z)) := by
  let B := (1-S.q)*S.K
  have hb : 0 ≤ B := mul_nonneg (sub_nonneg.mpr S.qu.le) S.Kp
  have hr : 2*B < (1-S.q)*S.R := by
    unfold B
    linarith [mul_lt_mul_of_pos_left S.Rp (sub_pos.mpr S.qu)]
  let ε := S.τ.real univ
  have hp : 0 < ε := S.Tp
  let δ := ε / (B+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hw : δ * B < ε := by
    unfold δ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨r,_,h1,hc⟩ := contraction S.qp S.qu hb
    (show 0 < S.R by linarith [S.Kp,S.Rp]) hr hd hw
  let ρ := max r (1/2)
  have hr0 : 0 < ρ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_right ..)
  refine ⟨δ,ρ,hd,hr0,max_lt h1 (by norm_num),fun f hf n => ?_⟩
  induction n with
  | zero =>
    intro x z
    rw [S.eval_zero f hf.1,S.eval_zero f hf.1,pow_zero]
    have h := mul_nonneg hd.le (add_nonneg (S.Vp x) (S.Vp z))
    have hx := hf.2 x
    have hz := hf.2 z
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hz.1,hz.2]
  | succ n ih =>
    intro x z
    let s := S.V x + S.V z
    let τ := if s ≤ S.R then S.τ else 0
    have hs : 0 ≤ s := add_nonneg (S.Vp x) (S.Vp z)
    have hτ : τ ≤ S.P 1 x ∧ τ ≤ S.P 1 z := by
      unfold τ s
      split_ifs with h
      · exact ⟨S.minor x (by linarith [S.Vp z]),S.minor z (by linarith [S.Vp x])⟩
      exact ⟨Measure.zero_le _,Measure.zero_le _⟩
    letI : IsFiniteMeasure τ := by unfold τ; split <;> infer_instance
    have hτ' : τ.real univ = if s ≤ S.R then ε else 0 := by
      unfold τ; split <;> simp [ε]
    have hi := common_bound hτ.1 hτ.2 S.Vp (S.finite 1 x) (S.finite 1 z)
      (S.test hf n) (by positivity) hd.le ih
    rw [hτ'] at hi
    have he (y) : S.eval (n+1) f y = ∫ z, S.eval n f z ∂S.P 1 y := by
      rw [add_comm]; exact S.semigroup f hf _ _ _
    rw [he,he]
    refine hi.trans ?_
    have hd' : (∫ y, S.V y ∂S.P 1 x) + (∫ y, S.V y ∂S.P 1 z) ≤ S.q*s + 2*B := by
      unfold s B
      linarith [S.drift x,S.drift z]
    rw [pow_succ, mul_div_right_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hw' : 0 ≤ 2 + δ*s := by positivity
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hd' hd.le) _).trans
      ((hc s hs).trans (mul_le_mul_of_nonneg_right (le_max_left r (1/2)) hw'))

end Skeleton
end RenewableSelfRevision.HistoricalFieldAudit
