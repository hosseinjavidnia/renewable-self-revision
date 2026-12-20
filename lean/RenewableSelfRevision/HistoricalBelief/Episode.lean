import RenewableSelfRevision.HistoricalDynamics.Alternating
import RenewableSelfRevision.HistoricalInformation.Coin
import RenewableSelfRevision.HistoricalBasal.Risk

noncomputable section
namespace RenewableSelfRevision.HistoricalBelief.Episode
open HistoricalInformation Real Set MeasureTheory Filter Topology
open scoped Classical

variable {X : Type*} [MeasurableSpace X] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {r d L p t : ℝ} {E : Set X}

theorem typed (h : tv P Q ≤ L*d) (he : MeasurableSet E) :
    |P.real E-Q.real E| ≤ L*d :=
  abs_sub_le_iff.mpr ⟨(le_tv he).trans h,(le_tv he).trans ((tv_swap Q P).trans h)⟩

theorem anchor (h : tv P Q ≤ L*d) (he : MeasurableSet E) (hd : d ≤ r) (hl : 0 ≤ L) : max 0 (Q.real E-L*r) ≤ P.real E := by
  apply max_le measureReal_nonneg
  exact sub_le_comm.mpr ((abs_sub_le_iff.mp (typed P Q h he)).2.trans
    (mul_le_mul_of_nonneg_left hd hl))

theorem subsetOn {I : Type*} (p : I → ℝ) (hp : ∀ i,p i ∈ Icc (0:ℝ) 1)
    (s t : Finset I) (h : s ⊆ t) {a : ℝ} (ha : ∀ i ∈ s,a ≤ p i) :
    (∏ i ∈ t, (1-p i)) ≤ (∏ i ∈ s,(1-p i)) ∧ (∏ i ∈ s,(1-p i)) ≤ (1-a)^s.card := by
  constructor
  · rw [←Finset.prod_sdiff h]
    exact mul_le_of_le_one_left (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp i).2)
      (Finset.prod_le_one (fun i _ => sub_nonneg.mpr (hp i).2)
        (fun i _ => sub_le_self _ (hp i).1))
  rw [←Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ => sub_nonneg.mpr (hp i).2)
    (fun i hi => sub_le_sub_left (ha i hi) _)

theorem eventuallyOn (hp : 0 < p) (hu : p ≤ 1) (N : ℕ → X → ℕ) (g : ℕ → X → ℝ)
    (hN : ∀ᵐ x ∂P,Tendsto (fun n => N n x) atTop atTop)
    (hm : ∀ n,Measurable (g n)) (hg : ∀ n x,g n x ∈ Icc (0:ℝ) ((1-p)^N n x)) :
    Tendsto (fun n => ∫ x,g n x ∂P) atTop (𝓝 0) := by
  have he : (0:ℝ) = ∫ _ : X,(0:ℝ) ∂P := by simp
  rw [he]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
  · exact fun n => (hm n).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (hg _ _).1]
    exact (hg n x).2.trans (pow_le_one₀ (sub_nonneg.mpr hu) (by linarith))
  filter_upwards [hN] with x hx
  exact squeeze_zero (fun n => (hg n x).1) (fun n => (hg n x).2)
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hu) (by linarith)).comp hx)

theorem poisson (a p : ℝ) :
    HasSum (fun n => Predictor.poisson a n*(1-p)^n) (exp (-(a*p))) ∧
    HasSum (fun n => Predictor.poisson a n*((n:ℝ)*p)) (a*p) := by
  constructor
  · simpa [mul_neg] using HistoricalDynamics.Descendants.poissonPGF a (1-p)
  simpa only [mul_assoc] using (Predictor.poisson_mean a).mul_right p

theorem continuous (p t : ℝ) :
    Tendsto (fun r : ℝ => 1-exp (-(r*p*t))) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun r : ℝ => 1-exp (-(r*p*t))) := by fun_prop
  simpa using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto

end RenewableSelfRevision.HistoricalBelief.Episode
