import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Tactic.Linarith

/-! Variational identity for all probability laws on a common measurable
path space. Both singular laws and infinite log likelihoods are retained. -/
noncomputable section
namespace RenewableSelfRevision.Sparse.Paths
open MeasureTheory InformationTheory Set Real Filter
open scoped ENNReal Classical
variable {X : Type*} [MeasurableSpace X] (P : Measure X) (E : Set X) (V : X → ℝ)

def mass := ∫ x in E, exp (V x) ∂P
def optimizer := (P.restrict E).tilted V
def objective (μ : Measure X) : EReal :=
  (klDiv μ P : EReal) - ((∫ x, V x ∂μ : ℝ) : EReal)
def costs := {a : EReal | ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ E = 1 ∧ a = objective P V μ}
def value : EReal := if mass P E V = 0 then ⊤ else ((-log (mass P E V) : ℝ) : EReal)

variable {P E V} {μ : Measure X}

theorem int [IsFiniteMeasure μ] (hm : Measurable V) {B : ℝ} (hb : ∀ x, |V x| ≤ B) :
    Integrable V μ :=
  (integrable_const B).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb _)

theorem int_exp [IsFiniteMeasure μ] (hm : Measurable V) {B : ℝ} (hb : ∀ x, |V x| ≤ B) :
    Integrable (fun x => exp (V x)) μ := by
  refine (integrable_const (exp B)).mono' hm.exp.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((le_abs_self _).trans (hb _))

theorem restrict_ac [IsProbabilityMeasure μ] (hs : MeasurableSet E) (he : μ E = 1)
    (h : μ ≪ P) : μ ≪ P.restrict E := by
  have hh : ∀ᵐ x ∂μ, x ∈ E := ae_iff.mpr ((prob_compl_eq_zero_iff hs).mpr he)
  simpa only [Measure.restrict_eq_self_of_ae_mem hh] using h.restrict E

variable [IsProbabilityMeasure P] [IsProbabilityMeasure μ]

theorem restrict_llr (hs : MeasurableSet E) (he : μ E = 1)
    (h : μ ≪ P) : llr μ (P.restrict E) =ᵐ[μ] llr μ P := by
  have hh : ∀ᵐ x ∂μ, x ∈ E := ae_iff.mpr ((prob_compl_eq_zero_iff hs).mpr he)
  filter_upwards [hh,neg_llr h,neg_llr (restrict_ac hs he h),Measure.rnDeriv_restrict P μ hs]
    with x hx h1 h2 h3
  apply neg_injective
  rw [Pi.neg_apply] at h1 h2
  rw [h2,h1,llr,llr,h3,indicator_of_mem hx]

theorem likelihood (hs : MeasurableSet E) (he : μ E = 1) (h : μ ≪ P)
    (hm : Measurable V) {B : ℝ} (hb : ∀ x, |V x| ≤ B) :
    llr μ (optimizer P E V) =ᵐ[μ] fun x => -V x + log (mass P E V) + llr μ P x := by
  refine (llr_tilted_right (restrict_ac hs he h) (int_exp hm hb)).trans ?_
  filter_upwards [restrict_llr hs he h] with x hx
  rw [hx,mass]

theorem finite_iff (hs : MeasurableSet E) (he : μ E = 1)
    (hm : Measurable V) {B : ℝ} (hb : ∀ x, |V x| ≤ B) :
    klDiv μ (optimizer P E V) ≠ ⊤ ↔ klDiv μ P ≠ ⊤ := by
  rw [klDiv_ne_top_iff,klDiv_ne_top_iff]
  have hi : Integrable (fun x => -V x + log (mass P E V)) μ :=
    (int hm hb).neg.add (integrable_const _)
  constructor
  · rintro ⟨hac,hint⟩
    have h := hac.trans ((tilted_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict)
    refine ⟨h,?_⟩
    apply (hint.sub hi).congr
    filter_upwards [likelihood hs he h hm hb] with x hx
    simp [hx]
  rintro ⟨h,hint⟩
  exact ⟨(restrict_ac hs he h).trans (absolutelyContinuous_tilted (int_exp hm hb)),
    (hi.add hint).congr (likelihood hs he h hm hb).symm⟩

theorem excess (hs : MeasurableSet E) (he : μ E = 1) (hp : P E ≠ 0)
    (hm : Measurable V) {B : ℝ} (hb : ∀ x, |V x| ≤ B) :
    objective P V μ = (klDiv μ (optimizer P E V) : EReal) + ((-log (mass P E V) : ℝ) : EReal) := by
  haveI : NeZero (P.restrict E) := ⟨mt Measure.restrict_eq_zero.mp hp⟩
  haveI : IsProbabilityMeasure (optimizer P E V) := isProbabilityMeasure_tilted (int_exp hm hb)
  by_cases hh : klDiv μ P = ⊤
  · have hh' := not_ne_iff.mp (mt (finite_iff hs he hm hb).mp (not_not.mpr hh))
    rw [objective,hh,hh',EReal.coe_ennreal_top,EReal.top_add_coe,EReal.top_sub_coe]
  have hh' := (finite_iff hs he hm hb).mpr hh
  obtain ⟨h,hi⟩ := klDiv_ne_top_iff.mp hh
  rw [objective,←EReal.coe_ennreal_toReal hh,←EReal.coe_ennreal_toReal hh',←EReal.coe_sub,
    ←EReal.coe_add,toReal_klDiv_of_measure_eq h (by simp),
    toReal_klDiv_of_measure_eq (klDiv_ne_top_iff.mp hh').1 (by simp)]
  have he' := integral_llr_tilted_right (restrict_ac hs he h) (int hm hb) (int_exp hm hb)
    ((integrable_congr (restrict_llr hs he h)).mpr hi)
  rw [integral_congr_ae (restrict_llr hs he h)] at he'
  unfold optimizer mass
  rw [he',add_neg_cancel_right]

end RenewableSelfRevision.Sparse.Paths
