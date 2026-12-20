import RenewableSelfRevision.WitnessAudit.Ticks
import RenewableSelfRevision.Remote.Entry
import RenewableSelfRevision.ReturnTime.Drift
import RenewableSelfRevision.ReturnTime.Balance
import Mathlib.MeasureTheory.Integral.Layercake

noncomputable section
namespace RenewableSelfRevision.WitnessAudit
open Finset MeasureTheory Real Predictor Stage ProbabilityTheory
open scoped ENNReal
variable {S : Type} [Fintype S] {R : S → S → Prop} {s : S}
    {r : Rates} {ε T : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {m : ℕ} {vis : ℕ → Stage S → Measure Ω} {Y : ℕ → Ω → ℝ}

def bare (L t : ℝ) (n : ℕ) := exp (-L*t) * t^n
def beta (r : Rates) (m : ℕ) (ε t : ℝ) :=
  bare (r.cap m) t (m+4) / (m+4).factorial *
    (r.a*r.k*r.g^(m-1)*r.s*r.c^2*ε^(m+3))

theorem optimum {L : ℝ} (hL : 0 < L) (hm : 0 < m) (ht : 0 < T)
    (hd : T ≠ m/L) : bare L T m < bare L (m/L) m := by
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  let x := L*T/m - 1
  have hx : x ≠ 0 := by
    intro he
    have hz : L*T/m = 1 := sub_eq_zero.mp he
    apply hd
    rw [eq_div_iff hL.ne',mul_comm,←div_eq_one_iff_eq hn.ne']
    exact hz
  have h : T < exp x * (m/L) := by
    have e := add_one_lt_exp hx
    dsimp [x] at e ⊢
    rw [sub_add_cancel] at e
    convert mul_lt_mul_of_pos_right e (div_pos hn hL) using 1
    field_simp
  unfold bare
  refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h ht.le hm.ne') (exp_pos _)) ?_
  rw [mul_pow,←exp_nat_mul,←mul_assoc,←exp_add]
  congr 2
  unfold x
  field_simp
  ring

theorem Ticks.entry (h : Ticks R s r ε T (Fintype.card S) vis Y)
    (he : 0 < ε) (ht : 0 < T) (hg : ∀ t, Relation.ReflTransGen R s t) :
    0 < beta r (Fintype.card S) ε T ∧
    beta r (Fintype.card S) ε T ≤ (vis (Fintype.card S+4) done).real Set.univ := by
  haveI : Nonempty S := ⟨s⟩
  have hm : 1 ≤ Fintype.card S := Fintype.card_pos
  obtain ⟨hl,hw⟩ := size (r:=r) (ε:=ε) _ hm
  have hx := h.follow hm he (found hg r ε) (i:=0) (by rw [zero_add,hl])
  rw [h.law,poisson,hl,hw,←neg_mul] at hx
  have hu := r.positive hm
  unfold beta bare
  constructor
  · have := r.ha
    have := r.hk
    have := r.hg
    have := r.hs
    have := r.hc
    positivity
  apply le_trans _ hx
  rw [mul_pow]
  exact le_of_eq (by field_simp)

variable {μ : Measure Ω} {D I : Ω → ℝ} {A : Set Ω}
theorem first (h : MeasurePreserving (fun w => (I w,D w)) μ (Remote.Entry.contest r.a r.w))
    (ok : ∀ w ∈ A, I w < D w) : μ.real A ≤ r.a/(r.a+r.w) := by
  haveI := isProbabilityMeasure_expMeasure r.ha
  haveI := isProbabilityMeasure_expMeasure r.hw
  haveI : IsProbabilityMeasure (Remote.Entry.contest r.a r.w) := by
    unfold Remote.Entry.contest
    infer_instance
  haveI : IsProbabilityMeasure μ := ⟨by
    rw [← Set.preimage_univ (f:=fun v => (I v,D v)),← Measure.map_apply h.measurable MeasurableSet.univ,
      h.map_eq,measure_univ]⟩
  rw [←Remote.Entry.win r.ha r.hw,measureReal_def (μ:=Remote.Entry.contest _ _),
    ←h.map_eq,Measure.map_apply h.measurable Remote.Entry.measurable]
  exact measureReal_mono (fun w hw => ok w hw)

theorem stopped {w : ℝ} (hw : 0 < w) (h : MeasurePreserving D μ (expMeasure w))
    {τ : Ω → ℝ≥0∞} (hτ : ∀ v, τ v ≤ ENNReal.ofReal (D v)) :
    (∫⁻ v, τ v ∂μ) ≤ ENNReal.ofReal (1/w) := by
  refine (lintegral_mono hτ).trans ?_
  change (∫⁻ v, ENNReal.ofReal (id (D v)) ∂μ) ≤ _
  rw [← lintegral_map' measurable_id.ennreal_ofReal.aemeasurable h.measurable.aemeasurable,
    h.map_eq]
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0
  simp_rw [neg_mul] at hi
  have he := ReturnTime.discounted hw 1
  simp only [one_mul] at he
  have hn : 0 ≤ᵐ[expMeasure w] (id : ℝ → ℝ) := by
    haveI := isProbabilityMeasure_expMeasure hw
    have hu := Remote.Entry.tail hw (le_refl 0)
    simp at hu
    filter_upwards [ae_iff.mpr (show expMeasure w ((Set.Ioi 0)ᶜ) = 0 by
      rw [measure_compl measurableSet_Ioi (measure_ne_top (expMeasure w) _),hu,measure_univ,tsub_self])] with v hv
    exact le_of_lt (by exact hv)
  rw [lintegral_eq_lintegral_meas_lt _ hn aemeasurable_id,← he,
      ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => (exp_pos _).le)]
  exact setLIntegral_mono' measurableSet_Ioi fun t ht => (Remote.Entry.tail hw (le_of_lt ht)).le

theorem conditional {w p : ℝ} (hw : 0 < w) (h : MeasurePreserving D μ (expMeasure w))
    {τ : Ω → ℝ≥0∞} (hτ : ∀ v, τ v ≤ ENNReal.ofReal (D v)) (hp : 0 < p) (ha : p ≤ μ.real A) :
    (∫⁻ v in A, τ v ∂μ).toReal / μ.real A ≤ 1/(w*p) :=
  (ReturnTime.conditional (hp.trans_le ha) hw zero_le_one (stopped hw h hτ)).trans
    (one_div_le_one_div_of_le (mul_pos hw hp) (mul_le_mul_of_nonneg_left ha hw.le))

end RenewableSelfRevision.WitnessAudit
