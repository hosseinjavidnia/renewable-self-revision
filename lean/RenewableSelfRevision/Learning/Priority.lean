import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set

noncomputable section

namespace RenewableSelfRevision.Learning

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Fix one hidden mode. The measure on all live prefixes includes aborts and timeouts.
The continuation value can depend on the exact time and state and on the observed mark. -/
structure Diagnostic (μ : Measure X) where
  good : Set X
  wrong : Set X
  mg : MeasurableSet good
  mw : MeasurableSet wrong
  disj : Disjoint good wrong
  value : X → ℝ
  hv : Integrable value μ
  lo : 0 ≤ value
  hi : ∀ x, value x ≤ 1

def conditionalValue (μ : Measure X) (v : X → ℝ) (A : Set X) : ℝ :=
  (∫ x in A, v x ∂μ) / μ.real A

theorem conditional_mass (μ : Measure X) [IsFiniteMeasure μ] (v : X → ℝ) (A : Set X) :
    μ.real A * conditionalValue μ v A = ∫ x in A, v x ∂μ := by
  by_cases h : μ.real A = 0
  · rw [h, zero_mul, setIntegral_measure_zero v ((measureReal_eq_zero_iff).mp h)]
  exact mul_div_cancel₀ _ h

def completed (d : Diagnostic μ) : ℝ := μ.real (d.good ∪ d.wrong)
def errorRate (d : Diagnostic μ) : ℝ := μ.real d.wrong / completed d
def extra (d : Diagnostic μ) : ℝ := ∫ x in (d.good ∪ d.wrong)ᶜ, d.value x ∂μ
def binary (d : Diagnostic μ) : ℝ :=
  completed d * ((1 - errorRate d) * conditionalValue μ d.value d.good +
    errorRate d * conditionalValue μ d.value d.wrong)
def full (d : Diagnostic μ) : ℝ := ∫ x, d.value x ∂μ

theorem wrong_mass (d : Diagnostic μ) : completed d * errorRate d = μ.real d.wrong := by
  by_cases h : completed d = 0
  · have hh : μ.real d.wrong ≤ completed d := measureReal_mono subset_union_right
    rw [h, zero_mul]
    exact le_antisymm measureReal_nonneg (hh.trans h.le)
  exact mul_div_cancel₀ _ h

theorem good_mass (d : Diagnostic μ) : completed d * (1 - errorRate d) = μ.real d.good := by
  rw [mul_sub, mul_one, wrong_mass, completed, measureReal_union d.disj d.mw, add_sub_cancel_right]

theorem diagnostic_value (d : Diagnostic μ) : full d = binary d + extra d := by
  unfold full binary extra
  rw [mul_add, ← mul_assoc, good_mass, ← mul_assoc, wrong_mass, conditional_mass,
    conditional_mass, ← setIntegral_union d.disj d.mw d.hv.integrableOn d.hv.integrableOn,
    integral_add_compl (d.mg.union d.mw) d.hv]

theorem diagnostic_binary_iff (d : Diagnostic μ) :
    full d = binary d ↔ d.value =ᵐ[μ.restrict (d.good ∪ d.wrong)ᶜ] 0 := by
  rw [diagnostic_value, add_eq_left, extra,
    integral_eq_zero_iff_of_nonneg d.lo d.hv.integrableOn]

omit [IsFiniteMeasure μ] in
theorem extra_nonneg (d : Diagnostic μ) : 0 ≤ extra d := integral_nonneg d.lo

theorem extra_upper (d : Diagnostic μ) : extra d ≤ μ.real (d.good ∪ d.wrong)ᶜ := by
  have h := setIntegral_mono_on (μ := μ) d.hv.integrableOn (integrable_const 1).integrableOn
    (d.mg.union d.mw).compl fun x _ => d.hi x
  simpa [extra, setIntegral_const] using h

omit [IsFiniteMeasure μ] in
theorem timeout_mass (d : Diagnostic μ) (T : Set X) (hT : MeasurableSet T)
    (ht : ∀ x ∈ T, d.value x = 1) : (∫ x in T, d.value x ∂μ) = μ.real T := by
  rw [setIntegral_congr_fun hT (show EqOn d.value (fun _ => 1) T from fun x hx => ht x hx),
    setIntegral_const, smul_eq_mul, mul_one]

variable {ν : Measure X} [IsFiniteMeasure ν]

def mix (p a b : ℝ) : ℝ := (1-p)*a + p*b

theorem priority_value (L : Diagnostic μ) (H : Diagnostic ν) (p : ℝ) :
    mix p (full L) (full H) =
      mix p (binary L) (binary H) + mix p (extra L) (extra H) := by
  rw [diagnostic_value L, diagnostic_value H]
  unfold mix
  ring

theorem priority_exact_iff (L : Diagnostic μ) (H : Diagnostic ν) {p : ℝ}
    (hp : 0 < p) (hq : p < 1) :
    mix p (full L) (full H) = mix p (binary L) (binary H) ↔
    L.value =ᵐ[μ.restrict (L.good ∪ L.wrong)ᶜ] 0 ∧
    H.value =ᵐ[ν.restrict (H.good ∪ H.wrong)ᶜ] 0 := by
  rw [← diagnostic_binary_iff L, ← diagnostic_binary_iff H]
  constructor
  · intro h
    rw [priority_value, add_eq_left, mix] at h
    have hg : 0 < 1 - p := sub_pos.mpr hq
    have hl := extra_nonneg L
    have hh := extra_nonneg H
    constructor
    · rw [diagnostic_value, add_eq_left]
      exact le_antisymm (le_of_mul_le_mul_left (by nlinarith [mul_nonneg hp.le hh]) hg) hl
    · rw [diagnostic_value, add_eq_left]
      exact le_antisymm (le_of_mul_le_mul_left (by nlinarith [mul_nonneg hg.le hl]) hp) hh
  · rintro ⟨hl, hh⟩
    rw [hl, hh]

theorem win_from_binary (L : Diagnostic μ) (H : Diagnostic ν) {p v : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (h : v < mix p (binary L) (binary H)) :
    v < mix p (full L) (full H) := by
  rw [priority_value]
  exact lt_add_of_lt_of_nonneg h (add_nonneg
    (mul_nonneg (sub_nonneg.mpr hq) (extra_nonneg L)) (mul_nonneg hp (extra_nonneg H)))

/-- Here the four payoffs are conditional values on the live completed branches.
They may be replaced by immediate payoffs only when those coincide. -/
theorem priority_common (L : Diagnostic μ) (H : Diagnostic ν) (p s : ℝ)
    (hs : completed L = s) (ht : completed H = s) :
    let a := conditionalValue μ L.value L.good
    let b := conditionalValue μ L.value L.wrong
    let c := conditionalValue ν H.value H.wrong
    let d := conditionalValue ν H.value H.good
    mix p (full L) (full H) =
      s * (mix p a d - (1 - p)*errorRate L*(a-b) - p*errorRate H*(d-c))
      + mix p (extra L) (extra H) := by
  rw [priority_value, binary, binary, hs, ht]
  unfold mix
  ring

theorem probe_dominated (d : Diagnostic μ) {a : ℝ} (ha : 0 ≤ a)
    (hμ : μ.real univ ≤ 1) (h : ∀ x, d.value x ≤ a) : full d ≤ a := by
  unfold full
  refine (integral_mono d.hv (integrable_const a) h).trans ?_
  rw [integral_const, smul_eq_mul]
  exact mul_le_of_le_one_left ha hμ

theorem dominant_action (L : Diagnostic μ) (H : Diagnostic ν) {a b p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hμ : μ.real univ ≤ 1) (hν : ν.real univ ≤ 1)
    (hl : ∀ x, L.value x ≤ a) (hh : ∀ x, H.value x ≤ b) :
    mix p (full L) (full H) ≤ mix p a b :=
  add_le_add (mul_le_mul_of_nonneg_left (probe_dominated L ha hμ hl) (sub_nonneg.mpr hq))
    (mul_le_mul_of_nonneg_left (probe_dominated H hb hν hh) hp)




open scoped ENNReal NNReal

def liveCoin : Measure Bool := (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

instance : IsFiniteMeasure liveCoin := by
  constructor
  norm_num [liveCoin, Measure.smul_apply, Measure.add_apply]

def timeoutTest : Diagnostic liveCoin where
  good := {true}
  wrong := ∅
  mg := measurableSet_singleton _
  mw := MeasurableSet.empty
  disj := disjoint_empty _
  value := fun b => if b then 9 / 10 else 1
  hv := Integrable.of_finite
  lo := by intro b; cases b <;> norm_num
  hi := by intro b; cases b <;> norm_num

theorem live_coin_mass (b : Bool) : liveCoin.real {b} = 1 / 2 := by
  cases b <;> norm_num [liveCoin, measureReal_def, Measure.smul_apply,
    Measure.add_apply, Measure.dirac_apply, Set.indicator, ENNReal.toReal_mul, ENNReal.toReal_div]

theorem timeout_discrepancy : completed timeoutTest = 1 / 2 ∧
    binary timeoutTest = 9 / 20 ∧ full timeoutTest = 19 / 20 := by
  have hh : full timeoutTest = 19 / 20 := by
    rw [full, integral_fintype _ timeoutTest.hv]
    simp only [live_coin_mass, smul_eq_mul]
    norm_num [timeoutTest, Fintype.sum_bool]
  have he : extra timeoutTest = 1 / 2 := by
    rw [extra, timeout_mass timeoutTest _ (timeoutTest.mg.union timeoutTest.mw).compl]
    · have hset : (timeoutTest.good ∪ timeoutTest.wrong)ᶜ = {false} := by
        ext b; cases b <;> simp [timeoutTest]
      rw [hset, live_coin_mass]
    · intro b hb
      cases b <;> simp_all [timeoutTest]
  refine ⟨?_, ?_, hh⟩
  · simp only [completed, timeoutTest, union_empty, live_coin_mass]
  · linarith [diagnostic_value timeoutTest]

end RenewableSelfRevision.Learning



