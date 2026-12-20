import RenewableSelfRevision.HistoricalFieldAudit.Holds
import RenewableSelfRevision.HistoricalFieldAudit.Uniform

/-! Only primitive quantities are independent. The physical clock may use the full history. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open ProbabilityTheory MeasureTheory Real Set
open HistoricalDynamics.Fields

theorem holds_nonnegative {ks : List ℝ} (h : valid ks) : ∀ᵐ s ∂holds ks, 0 ≤ s := by
  letI := holds_prob h
  have he (n : ℕ) : ∀ᵐ s ∂holds ks, -(1:ℝ)/((n:ℝ)+1) < s := by
    rw [ae_iff]
    have ht : -(1:ℝ)/((n:ℝ)+1) < 0 := by
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
    simp only [not_lt]
    rw [← measureReal_eq_zero_iff,show {a : ℝ | a ≤ -1/(n+1)} = Iic (-1/(n+1:ℝ)) from rfl,
      holds_cdf h,if_neg (not_le.mpr ht)]
  filter_upwards [ae_all_iff.mpr he] with s hs
  have hl : Filter.Tendsto (fun n : ℕ => -(1:ℝ)/((n:ℝ)+1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_mono (fun n : ℕ => show (n:ℝ) ≤ n+1 by simp) tendsto_natCast_atTop_atTop)
  exact le_of_tendsto hl (Filter.Eventually.of_forall fun n => (hs n).le)

def race (U : ℝ) : Set (ℝ × ℝ) := {p | p.1/U < p.2}

theorem race_meas (U : ℝ) : MeasurableSet (race U) :=
  measurableSet_lt (measurable_fst.div_const _) measurable_snd

theorem race_probability {ks : List ℝ} (h : valid ks) {ω U : ℝ} (hw : 0 < ω) (hu : 0 < U) :
    ((holds ks).prod (expMeasure ω)).real (race U) =
      (ks.map (fun k => k/(k + ω/U))).prod := by
  letI := holds_prob h
  letI := isProbabilityMeasure_expMeasure hw
  have hc : Integrable ((race U).indicator (1 : ℝ × ℝ → ℝ)) ((holds ks).prod (expMeasure ω)) :=
    (integrable_const _).indicator (race_meas U)
  rw [← integral_indicator_one (race_meas U),integral_prod _ hc,← discount h (div_pos hw hu).le]
  refine integral_congr_ae ((holds_nonnegative h).mono fun s hs => ?_)
  dsimp only
  change (∫ x, (Ioi (s/U)).indicator (1 : ℝ → ℝ) x ∂expMeasure ω) = _
  rw [integral_indicator_one measurableSet_Ioi,measureReal_def,
    Remote.Entry.tail hw (div_nonneg hs hu.le),ENNReal.toReal_ofReal (exp_pos _).le]
  congr 2
  ring

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} [IsProbabilityMeasure μ] {ν : Measure β}
  {S D : α → ℝ} {Y : α → β} {ks : List ℝ} {ω U : ℝ}

def completed (A : α → ℝ → ℝ) (S D : α → ℝ) : Set α :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ t < D x ∧ S x ≤ A x t}

theorem upper (h : valid ks) (hw : 0 < ω) (hu : 0 < U)
    (law : MeasurePreserving (fun x => (S x,D x)) μ ((holds ks).prod (expMeasure ω)))
    (A : α → ℝ → ℝ) (ha : ∀ x t, 0 ≤ t → A x t ≤ U*t) :
    μ.real (completed A S D) ≤ (ks.map (fun k => k/(k + ω/U))).prod := by
  rw [← race_probability h hw hu,measureReal_def,measureReal_def,← law.map_eq,
    Measure.map_apply law.measurable (race_meas _)]
  refine measureReal_mono ?_
  rintro x ⟨t,ht,hd,hs⟩
  exact lt_of_le_of_lt ((div_le_iff₀ hu).mpr (by rw [mul_comm];exact hs.trans (ha x t ht))) hd

theorem lower (h : valid ks) (hw : 0 < ω) {T γ c L : ℝ}
    (ht : 0 ≤ T) (hg : 0 ≤ γ) (hl : 0 ≤ L)
    (hk : ∀ k ∈ ks, k ≤ L)
    (law : MeasurePreserving (fun x => (Y x,S x,D x)) μ
      (ν.prod ((holds ks).prod (expMeasure ω))))
    {E : Set β} (he : MeasurableSet E) (hp : c ≤ ν.real E)
    (A : α → ℝ → ℝ) (ha : ∀ x, Y x ∈ E → γ ≤ A x T) :
    c * (exp (-L*γ)*ks.prod*(γ^ks.length / ks.length.factorial)) * exp (-(ω*T)) ≤
      μ.real {x | ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧ t < D x ∧ S x ≤ A x t} := by
  letI := holds_prob h
  letI := isProbabilityMeasure_expMeasure hw
  have hprob : exp (-L*γ)*ks.prod*(γ^ks.length / ks.length.factorial) ≤
      (holds ks).real (Iic γ) := by
    rw [holds_cdf h,if_pos hg]
    exact deadline _ hl hg fun k hx => ⟨(h k hx).le,hk k hx⟩
  let B := E ×ˢ (Iic γ ×ˢ Ioi T)
  have hb : MeasurableSet B := he.prod (measurableSet_Iic.prod measurableSet_Ioi)
  have eq : μ.real ((fun x => (Y x,S x,D x)) ⁻¹' B) =
      ν.real E * (holds ks).real (Iic γ) * exp (-(ω*T)) := by
    unfold B
    rw [measureReal_def,← Measure.map_apply law.measurable hb,law.map_eq,
      Measure.prod_prod,Measure.prod_prod,ENNReal.toReal_mul,ENNReal.toReal_mul,
      Remote.Entry.tail hw ht,ENNReal.toReal_ofReal (exp_pos _).le,← mul_assoc]
    rfl
  calc
    _ ≤ ν.real E * (holds ks).real (Iic γ) * exp (-(ω*T)) := by
        have hprod := nonneg ks fun i hi => (h i hi).le
        gcongr
    _ = _ := eq.symm
    _ ≤ _ := by
      refine measureReal_mono ?_
      intro x hx
      exact ⟨T,ht,le_rfl,hx.2.2,(show S x ≤ γ from hx.2.1).trans (ha x hx.1)⟩

end RenewableSelfRevision.HistoricalFieldAudit
