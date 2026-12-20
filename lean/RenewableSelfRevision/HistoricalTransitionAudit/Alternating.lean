import RenewableSelfRevision.HistoricalTransitionAudit.Common

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Tree
open Real MeasureTheory ProbabilityTheory Finset HistoricalDynamics.Descendants Predictor Set
open Filter Topology
open scoped ENNReal

def G (a b s : ℝ) := exp (a*(exp (b*(s-1))-1))

theorem alternatingLaw (a b : ℝ) (n : ℕ) :
    1-generation (pair a b) (2*n) false=(G a b)^[n] 0 := by
  induction n with
  | zero => simp [generation]
  | succ n ih =>
    rw [Function.iterate_succ_apply',←ih]
    exact alternatingRec _ _ _

theorem least {a b : ℝ} (ha : 0≤a) (hb : 0≤b) :
    IsLeast {q | q∈Icc (0:ℝ) 1 ∧ G a b q=q} (1-survival (pair a b) false) := by
  have hk := pairNN ha hb
  have ht : Tendsto (fun n => (G a b)^[n] 0) atTop
      (𝓝 (1-survival (pair a b) false)) := by
    refine (((limit hk false).comp
      (tendsto_atTop_mono (f:=id) (g:=fun n : ℕ => 2*n)
        (fun n => show n≤2*n by omega) tendsto_id)).const_sub 1).congr ?_
    exact alternatingLaw a b
  have hm : Monotone (G a b) := fun _ _ h => exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right h _) hb)) _) ha)
  have hc : Continuous (G a b) := by unfold G; fun_prop
  refine ⟨⟨?_,?_⟩,?_⟩
  · have hh := bounds hk false
    exact ⟨sub_nonneg.mpr hh.2,sub_le_self _ hh.1⟩
  · exact tendsto_nhds_unique ((hc.tendsto _).comp ht)
      ((ht.comp (tendsto_add_atTop_nat 1)).congr (fun _ => Function.iterate_succ_apply' ..))
  · rintro q ⟨h,hq⟩
    apply le_of_tendsto' ht
    intro n
    induction n with
    | zero => exact h.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (hm ih).trans hq.le

theorem envelope {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (n : ℕ) :
    generation (pair a b) (2*n) false ≤ (a*b)^n := by
  induction n with
  | zero => simp [generation]
  | succ n ih =>
    have hh := alternatingRec a b n
    rw [pow_succ]
    have h₁ := add_one_le_exp (b*((1-generation (pair a b) (2*n) false)-1))
    have h₂ := add_one_le_exp
      (a*(exp (b*((1-generation (pair a b) (2*n) false)-1))-1))
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha,
      mul_le_mul_of_nonneg_left ih (mul_nonneg ha hb)]

theorem expectation (a b : ℝ) (Y : ℕ → ℝ) (h0 : Y 0=1)
    (h₁ : ∀ n,Y (2*n+1)=Y (2*n)*a) (h₂ : ∀ n,Y (2*n+2)=Y (2*n+1)*b) (n : ℕ) :
    Y (2*n)=(a*b)^n ∧ Y (2*n+1)=a*(a*b)^n ∧
    ∑ i∈range n,(Y (2*i+1)+Y (2*i+2))=(a+a*b)*∑ i∈range n,(a*b)^i := by
  have he (k : ℕ) : Y (2*k)=(a*b)^k := by
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      rw [show 2*(k+1)=2*k+2 by omega,h₂,h₁,ih,pow_succ,mul_assoc]
  refine ⟨he _,by rw [h₁,he,mul_comm],?_⟩
  rw [←totals]
  exact sum_congr rfl fun i _ => by rw [h₂,h₁,he,pow_succ];ring

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem periods (R : Ω → V → V → Prop) (x : V)
    (hm : ∀ n,MeasurableSet (living R x n))
    (N : ℕ → Ω → Bool → ℕ) (he : ∀ n ω,ω ∈ living R x n ↔ ∃ j,N n ω j≠0)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (h : a*b<1) (hp : OneStep μ N (pair a b))
    (hi : ∀ ω j, N 0 ω j=if false=j then 1 else 0) :
    (∫⁻ ω, ∑' n, (living R x (2*n)).indicator (fun _ => (1:ℝ≥0∞)) ω ∂μ) ≤
      ENNReal.ofReal ((1-a*b)⁻¹) := by
  rw [lintegral_tsum (f:=fun i => (living R x (2*i)).indicator (fun _ => (1:ℝ≥0∞)))
    (fun i => (measurable_const.indicator (hm _)).aemeasurable),
    ←tsum_geometric_of_lt_one (mul_nonneg ha hb) h,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_of_lt_one (mul_nonneg ha hb) h)]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [lintegral_indicator (hm _),setLIntegral_const,one_mul]
  have hw := finite R x hm N he (pairNN ha hb) hp false hi (2*i)
  rw [measureReal_univ_eq_one,one_mul] at hw
  have hy := ENNReal.ofReal_le_ofReal (hw.trans_le (envelope ha hb i))
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at hy

end RenewableSelfRevision.HistoricalTransitionAudit.Tree
