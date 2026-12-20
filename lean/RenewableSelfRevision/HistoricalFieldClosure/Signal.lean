import RenewableSelfRevision.HistoricalFieldClosure.Bounds

/-! Spatially averaged deterministic and stochastic ligands, including strict nodal response. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalDynamics.Fields

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

def localLaw (ν : Measure K) (A : Set K) := (ν A)⁻¹ • ν.restrict A

omit [TopologicalSpace K] [CompactSpace K] [BorelSpace K] in
theorem local_probability {ν : Measure K} {A : Set K} (hp : ν A ≠ 0) (hf : ν A ≠ ⊤) :
    IsProbabilityMeasure (localLaw ν A) := by
  constructor
  rw [localLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,ENNReal.inv_mul_cancel hp hf]

omit [TopologicalSpace K] [CompactSpace K] [BorelSpace K] in
theorem local_formula (ν : Measure K) (A : Set K) (f : K → ℝ) :
    (∫ x, f x ∂localLaw ν A) = (ν.real A)⁻¹ * ∫ x in A, f x ∂ν := by
  rw [localLaw,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
  rfl

variable (μ : Measure K) [IsProbabilityMeasure μ]

def linear (f : Profile K) := ∫ x, f x ∂μ
def occupied (k : ℝ) (f : Profile K) := ∫ x, ligand k (f x) ∂μ

theorem int_profile (f : Profile K) : Integrable f μ :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (Eventually.of_forall f.norm_coe_le_norm)

omit [CompactSpace K] in
theorem int_signal {k : ℝ} (hk : 0 < k) (f : Profile K) :
    Integrable (fun x => ligand k (f x)) μ := by
  have hc : Continuous (ligand k) := continuous_iff_continuousAt.mpr fun x =>
    (ligandDerivative hk x).continuousAt
  refine (integrable_const 1).mono' (hc.comp f.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (range hk _).1]
  exact (range hk _).2.le

omit [TopologicalSpace K] [CompactSpace K] [BorelSpace K] in
theorem strict_mean {f g : K → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, f x < g x) : (∫ x, f x ∂μ) < ∫ x, g x ∂μ := by
  have hs : Function.support (g-f) ∈ ae μ :=
    h.mono fun _ hx => (sub_pos.mpr hx).ne'
  have hm : 0 < μ (Function.support (g-f)) := by
    have h₀ : Function.support (g-f) =ᵐ[μ] Set.univ := by
      filter_upwards [hs] with x hx
      exact propext ⟨fun _ => Set.mem_univ x,fun _ => hx⟩
    rw [measure_congr h₀,measure_univ]
    exact zero_lt_one
  have he := (integral_pos_iff_support_of_nonneg_ae
    (h.mono fun _ hx => (sub_pos.mpr hx).le) (hg.sub hf)).mpr
      hm
  rw [integral_sub hg hf] at he
  exact sub_pos.mp he

omit [CompactSpace K] in
theorem occupied_range {k : ℝ} (hk : 0 < k) (f : Profile K) :
    occupied μ k f ∈ Ioo (0:ℝ) 1 := by
  have hi := int_signal μ hk f
  have h₀ := strict_mean μ (integrable_const 0) hi
    (Eventually.of_forall fun x => (range hk _).1)
  have h₁ := strict_mean μ hi (integrable_const 1)
    (Eventually.of_forall fun x => (range hk _).2)
  simpa [occupied] using And.intro h₀ h₁

omit [CompactSpace K] in
theorem strict_response {k : ℝ} (hk : 0 < k) (f v : Profile K)
    (hp : ∀ᵐ x ∂μ, 0 < v x) :
    StrictMono (fun a : ℝ => occupied μ k (f + a • v)) := by
  intro a b hab
  refine strict_mean μ (int_signal μ hk _) (int_signal μ hk _) (hp.mono fun x hx => ?_)
  apply strict hk
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  exact add_lt_add_left (mul_lt_mul_of_pos_right hab hx) _

omit [CompactSpace K] in
theorem negative_response {k : ℝ} (hk : 0 < k) (f v : Profile K)
    (hp : ∀ᵐ x ∂μ, v x < 0) :
    StrictAnti (fun a : ℝ => occupied μ k (f + a • v)) := by
  intro a b hab
  refine strict_mean μ (int_signal μ hk _) (int_signal μ hk _) (hp.mono fun x hx => ?_)
  apply strict hk
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
  exact add_lt_add_left (mul_lt_mul_of_neg_right hab hx) _

omit [TopologicalSpace K] [CompactSpace K] [BorelSpace K] in
theorem gap {f g : K → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {b : ℝ} (h : ∀ x, |f x-g x| ≤ b) :
    |(∫ x, f x ∂μ)-(∫ x, g x ∂μ)| ≤ b := by
  rw [← integral_sub hf hg]
  refine abs_integral_le_integral_abs.trans ((integral_mono
    (hf.sub hg).abs (integrable_const b) h).trans ?_)
  simp

theorem linear_gap (f g : Profile K) : |linear μ f - linear μ g| ≤ ‖f-g‖ :=
  gap μ (int_profile μ f) (int_profile μ g) fun x => (f-g).norm_coe_le_norm x

theorem occupied_gap {k : ℝ} (hk : 0 < k) (f g : Profile K) :
    |occupied μ k f - occupied μ k g| ≤ (1/4:ℝ)*‖f-g‖ :=
  gap μ (int_signal μ hk f) (int_signal μ hk g) fun x =>
    (bounded hk _ _).trans (mul_le_mul_of_nonneg_left ((f-g).norm_coe_le_norm x) (by norm_num))

theorem average_bounds (P : Heat K) {β a : ℝ} (hb : 0 < β) (ha : 0 < a)
    {g f : Profile K} (hg : ∀ x, a ≤ g x) (hf : ∀ x, 0 ≤ f x)
    {t₀ t : ℝ} (h0 : 0 ≤ t₀) (ht : t₀ ≤ t) :
    linear μ (P.flow β g t f) ∈ Icc (a*(1-exp (-β*t₀))/β) (max ‖f‖ (‖g‖/β)) := by
  have hi := int_profile μ (P.flow β g t f)
  have h := P.profile_bounds hb ha hg hf h0 ht
  have hl := integral_mono (integrable_const _) hi (fun x => (h x).1)
  have hu := integral_mono hi (integrable_const _) (fun x => (h x).2)
  simpa [linear] using And.intro hl hu

end RenewableSelfRevision.HistoricalFieldClosure
