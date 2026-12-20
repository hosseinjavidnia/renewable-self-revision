import RenewableSelfRevision.Sparse.Entropy

noncomputable section
namespace RenewableSelfRevision.Sparse.Paths
open MeasureTheory InformationTheory Set Real Filter
open scoped ENNReal Classical
variable {X : Type*} [MeasurableSpace X] {P : Measure X} {E : Set X} {V : X → ℝ}
  [IsProbabilityMeasure P]

theorem mass_positive (hp : P E ≠ 0) (hm : Measurable V) {B : ℝ} (hb : ∀ x, |V x| ≤ B) :
    0 < mass P E V := by
  haveI : NeZero (P.restrict E) := ⟨mt Measure.restrict_eq_zero.mp hp⟩
  exact integral_exp_pos (int_exp hm hb)

theorem normalized (hs : MeasurableSet E) (hp : P E ≠ 0) (hm : Measurable V)
    {B : ℝ} (hb : ∀ x, |V x| ≤ B) :
    IsProbabilityMeasure (optimizer P E V) ∧ optimizer P E V E = 1 ∧
      objective P V (optimizer P E V) = value P E V := by
  haveI : NeZero (P.restrict E) := ⟨mt Measure.restrict_eq_zero.mp hp⟩
  haveI hi : IsProbabilityMeasure (optimizer P E V) := isProbabilityMeasure_tilted (int_exp hm hb)
  have he : optimizer P E V E = 1 := by
    apply (prob_compl_eq_zero_iff hs).mp
    exact tilted_absolutelyContinuous _ _ (by simp [Measure.restrict_apply hs.compl])
  refine ⟨hi,he,?_⟩
  rw [excess hs he hp hm hb,value,if_neg (mass_positive hp hm hb).ne',klDiv_self,
    EReal.coe_ennreal_zero,zero_add]

theorem strict {μ : Measure X} [IsProbabilityMeasure μ] (hs : MeasurableSet E)
    (he : μ E = 1) (hp : P E ≠ 0) (hm : Measurable V) {B : ℝ} (hb : ∀ x, |V x| ≤ B)
    (hn : μ ≠ optimizer P E V) : value P E V < objective P V μ := by
  haveI : IsProbabilityMeasure (optimizer P E V) := (normalized hs hp hm hb).1
  have hk : 0 < (klDiv μ (optimizer P E V) : EReal) :=
    EReal.coe_ennreal_pos.mpr (pos_iff_ne_zero.mpr (mt klDiv_eq_zero_iff.mp hn))
  rw [value,if_neg (mass_positive hp hm hb).ne',excess hs he hp hm hb]
  simpa only [zero_add] using EReal.add_lt_add_of_lt_of_le hk
    (le_refl ((-log (mass P E V):ℝ):EReal)) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)

omit [IsProbabilityMeasure P] in
theorem zero_event (hp : P E = 0) (V : X → ℝ) :
    value P E V = ⊤ ∧ ∀ a ∈ costs P E V, a = ⊤ := by
  constructor
  · simp [value,mass,Measure.restrict_eq_zero.mpr hp]
  rintro a ⟨μ,_,he,rfl⟩
  have h : ¬ μ ≪ P := fun h => one_ne_zero (he.symm.trans (h hp))
  rw [objective,klDiv_of_not_ac h,EReal.coe_ennreal_top,EReal.top_sub_coe]

theorem variational (P : Measure X) [IsProbabilityMeasure P] (hs : MeasurableSet E)
    (hm : Measurable V) {B : ℝ} (hb : ∀ x, |V x| ≤ B) :
    value P E V = sInf (costs P E V) := by
  by_cases hp : P E = 0
  · obtain ⟨hv,h⟩ := zero_event hp V
    rw [hv]
    exact top_unique (le_sInf (fun a ha => (h a ha).ge)) |>.symm
  obtain ⟨hi,he,hh⟩ := normalized hs hp hm hb
  refine le_antisymm (le_sInf ?_) (sInf_le ⟨_,hi,he,hh.symm⟩)
  rintro _ ⟨μ,hμ,hμ',rfl⟩
  by_cases h : μ = optimizer P E V
  · rw [h,hh]
  exact (strict hs hμ' hp hm hb h).le

theorem unweighted (P : Measure X) [IsProbabilityMeasure P] (hs : MeasurableSet E) :
    (if P E = 0 then ⊤ else ((-log (P E).toReal : ℝ) : EReal)) =
      sInf {a : EReal | ∃ μ : Measure X, IsProbabilityMeasure μ ∧ μ E = 1 ∧ a = (klDiv μ P : EReal)} := by
  have h := variational P hs (measurable_const (a:=(0:ℝ))) (B:=0) (fun _ => by simp)
  have h0 : mass P E 0 = (P E).toReal := by
    simp [mass,Measure.real]
  have h1 : (P E).toReal = 0 ↔ P E = 0 := by
    simp [ENNReal.toReal_eq_zero_iff,measure_ne_top P E]
  simpa only [show (fun _ : X => (0:ℝ)) = 0 from rfl,value,h0,h1,costs,objective,Pi.zero_apply,
    show ∀ μ : Measure X, integral μ (0 : X → ℝ) = 0 from fun μ => by simp,EReal.coe_zero,sub_zero] using h

end RenewableSelfRevision.Sparse.Paths
