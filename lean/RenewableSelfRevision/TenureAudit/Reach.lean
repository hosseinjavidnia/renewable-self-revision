import RenewableSelfRevision.Tenure.Cycles

noncomputable section
namespace RenewableSelfRevision.Tenure.Site
open MeasureTheory ProbabilityTheory Filter Set Topology Matrix Formation
open scoped Classical
variable {Ω S D : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [Fintype S] [DecidableEq S] [Fintype D] {P : Site S D}


structure Attempt (P : Site S D) (μ : Measure Ω) where
  reached : ℕ → D → S → Set Ω
  meas : ∀ n d i, MeasurableSet (reached n d i)
  init : ∀ d i, μ.real (reached 0 d i) = P.α d i
  lineage : ∀ n d j, ∀ᵐ ω ∂μ, ω ∈ reached (n+1) d j →
    ∃! i, ω ∈ reached n d i
  step : ∀ n d i j, μ.real (reached n d i ∩ reached (n+1) d j) =
    μ.real (reached n d i) * P.Q d i j

namespace Attempt
variable (A : P.Attempt μ) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem summing {I : Type*} [Fintype I] (B : I → Set Ω) (hB : ∀ i, MeasurableSet (B i))
    {X : Ω → ℝ} (hi : Integrable X μ)
    (hu : ∀ᵐ ω ∂μ, X ω ≠ 0 → ∃! i, ω ∈ B i) :
    ∫ ω, X ω ∂μ = ∑ i, ∫ ω in B i, X ω ∂μ := by
  simp_rw [←integral_indicator (hB _)]
  rw [←integral_finset_sum _ (fun i _ => hi.indicator (hB i))]
  apply integral_congr_ae
  filter_upwards [hu] with ω h
  by_cases hx : X ω = 0
  · simp [Set.indicator,hx]
  obtain ⟨i,hi',he⟩ := h hx
  rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem
    (fun h => hj (he j h)) _) (by simp)]
  exact (indicator_of_mem hi' _).symm

omit [Fintype D] in
theorem reached_age (n : ℕ) (d : D) (j : S) :
    μ.real (A.reached n d j) = (P.α d ᵥ* (P.Q d ^ n)) j := by
  induction n generalizing j with
  | zero => simp [A.init]
  | succ n ih =>
    have hh := A.meas (n+1) d j
    have he := summing (A.reached n d) (A.meas n d)
      ((integrable_const (μ:=μ) (1:ℝ)).indicator hh)
      ((A.lineage n d j).mono (fun ω h hu => h (by
        by_contra hn
        exact hu (indicator_of_notMem hn _))))
    rw [integral_indicator_const _ hh,smul_eq_mul,mul_one] at he
    rw [he,pow_succ,←vecMul_vecMul,vecMul,dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_indicator hh,Measure.restrict_restrict hh,inter_comm,
      setIntegral_const,smul_eq_mul,mul_one,A.step,ih]

theorem charged (n : ℕ) {X : Ω → ℝ} (hi : Integrable X μ)
    (hu : ∀ᵐ ω ∂μ, X ω ≠ 0 → ∃! p : D × S, ω ∈ A.reached n p.1 p.2)
    {f : D → S → ℝ} (hf : ∀ d i, ∫ ω in A.reached n d i, X ω ∂μ =
      μ.real (A.reached n d i) * f d i) :
    ∫ ω, X ω ∂μ = P.due f n := by
  rw [summing (fun p : D × S => A.reached n p.1 p.2)
    (fun p => A.meas n p.1 p.2) hi hu,Fintype.sum_prod_type,due]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [payoff,dotProduct_mulVec,dotProduct]
  exact Finset.sum_congr rfl fun i _ => (hf d i).trans (by rw [A.reached_age])

def account {f : D → S → ℝ} {X Y : Ω → ℝ} (c : ℕ → Ω → ℝ)
    (hn : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ c n ω)
    (hi : ∀ n, Integrable (c n) μ) (hs : Integrable Y μ)
    (hu : ∀ n, ∀ᵐ ω ∂μ, c n ω ≠ 0 → ∃! p : D × S, ω ∈ A.reached n p.1 p.2)
    (hf : ∀ n d i, ∫ ω in A.reached n d i, c n ω ∂μ =
      μ.real (A.reached n d i) * f d i)
    (hw : ∀ᵐ ω ∂μ, X ω = Y ω + ∑' n, c n ω) :
    P.Bill μ f X (∫ ω, Y ω ∂μ) where
  item := c
  setup := Y
  nn := hn
  hi := hi
  hs := hs
  hb := rfl
  charged n := A.charged n (hi n) (hu n) (hf n)
  whole := hw

end Attempt
end RenewableSelfRevision.Tenure.Site
