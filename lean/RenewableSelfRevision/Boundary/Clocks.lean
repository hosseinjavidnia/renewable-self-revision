import RenewableSelfRevision.Remote.Entry
import RenewableSelfRevision.Renewal.Seat

/-! Independent local arrival clocks. A zero rate is inactive. Its
dummy time is never compared with the deadline. -/
noncomputable section
namespace RenewableSelfRevision.Boundary.Clock
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Classical

def timer (r : ℝ) := if 0 < r then expMeasure r else Measure.dirac (0:ℝ)
instance (r : ℝ) : IsProbabilityMeasure (timer r) := by
  unfold timer
  split
  next h => exact isProbabilityMeasure_expMeasure h
  infer_instance

variable {I : Type*} [Fintype I] {t r : ℝ} {a : I → ℝ}

def quiet (r t : ℝ) : Set ℝ := {x | 0 < r → t < x}
def clocks (a : I → ℝ) := Measure.pi fun i => timer (a i)
def none (a : I → ℝ) (t : ℝ) := univ.pi (fun i => quiet (a i) t)

instance (a : I → ℝ) : IsProbabilityMeasure (clocks a) := by unfold clocks; infer_instance

theorem one (hr : 0 ≤ r) (ht : 0 ≤ t) :
    timer r (quiet r t) = ENNReal.ofReal (exp (-(r*t))) := by
  rcases hr.eq_or_lt with h|h
  · subst r; simp [quiet]
  rw [timer,if_pos h,show quiet r t = Ioi t by ext; simp [quiet,h]]
  exact Remote.Entry.tail h ht

theorem no_event (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ t) :
    clocks a (none a t) = ENNReal.ofReal (exp (-((∑ i, a i)*t))) := by
  rw [clocks,none,Measure.pi_pi,Finset.sum_mul,←Finset.sum_neg_distrib,Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]
  exact Finset.prod_congr rfl fun i _ => one (ha i) ht

theorem no_event_real (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ t) :
    (clocks a).real (none a t) = exp (-((∑ i, a i)*t)) := by
  rw [measureReal_def,no_event ha ht,ENNReal.toReal_ofReal (exp_pos _).le]

def first (a : I → ℝ) (t : ℝ) : Set (ℝ × (I → ℝ)) :=
  {u | u.1 ≤ t ∧ u.2 ∈ none a u.1}

omit [Fintype I] in
theorem first_iff (a : I → ℝ) (t : ℝ) (u : ℝ × (I → ℝ)) :
    u ∈ first a t ↔ u.1 ≤ t ∧ ∀ i, 0 < a i → u.1 < u.2 i := by
  simp [first,none,quiet,Set.mem_pi]

theorem measurable (a : I → ℝ) (t : ℝ) : MeasurableSet (first a t) := by
  rw [show first a t = {u : ℝ × (I → ℝ) | u.1 ≤ t ∧ ∀ i, 0 < a i → u.1 < u.2 i}
    by ext u; exact first_iff a t u]
  simp only [Set.setOf_and,Set.setOf_forall]
  exact (measurableSet_le measurable_fst measurable_const).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_fst ((measurable_pi_apply i).comp measurable_snd))

theorem entrance (hr : 0 < r) (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ t) :
    ((timer r).prod (clocks a)).real (first a t) =
      r/(r+∑ i, a i) * (1-exp (-((r+∑ i, a i)*t))) := by
  let K := r+∑ i, a i
  have hk : 0 < K := add_pos_of_pos_of_nonneg hr (Finset.sum_nonneg fun i _ => ha i)
  let f := fun x => clocks a (Prod.mk x ⁻¹' first a t)
  have hm : Measurable f := measurable_measure_prodMk_left (measurable a t)
  have he : exponentialPDF r * f = (Iic t).indicator
      (fun x => ENNReal.ofReal (r/K) * exponentialPDF K x) := by
    funext x
    rw [Pi.mul_apply]
    by_cases h : x ≤ t
    · have hq : Prod.mk x ⁻¹' first a t = none a x := by ext; simp [first,h]
      rw [indicator_of_mem (mem_Iic.mpr h)]
      rcases lt_or_ge x 0 with hx|hx
      · simp [exponentialPDF_of_neg hx]
      unfold f
      rw [hq,no_event ha hx,exponentialPDF_of_nonneg hx,exponentialPDF_of_nonneg hx,
        ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_mul (by positivity),
        ←mul_assoc (r/K),div_mul_cancel₀ _ hk.ne',mul_assoc,←exp_add]
      congr 3
      unfold K
      ring
    have hu : Prod.mk x ⁻¹' first a t = ∅ := by ext; simp [first,h]
    simp [f,hu,indicator_of_notMem (show x ∉ Iic t from h)]
  rw [measureReal_def,Measure.prod_apply (measurable a t),timer,if_pos hr]
  change (∫⁻ x, f x ∂volume.withDensity (exponentialPDF r)).toReal = _
  rw [lintegral_withDensity_eq_lintegral_mul _ (Remote.Entry.density r) hm,he,
    lintegral_indicator measurableSet_Iic,lintegral_const_mul _ (Remote.Entry.density _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),←cdf_expMeasure_eq_lintegral hk,
    cdf_expMeasure_eq hk,if_pos ht]

variable {n : ℕ} (a : Fin (n+1) → ℝ) (j : Fin (n+1))

def winner (t : ℝ) : Set (Fin (n+1) → ℝ) :=
  if 0 < a j then (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j) ⁻¹'
    first (fun i => a (j.succAbove i)) t else ∅

theorem gain (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ t) :
    (clocks a).real (winner a j t) =
      a j/(∑ i, a i) * (1-exp (-((∑ i, a i)*t))) := by
  rcases (ha j).eq_or_lt with h|h
  · simp [winner,←h]
  rw [winner,if_pos h,measureReal_def,clocks,
    (measurePreserving_piFinSuccAbove (fun i => timer (a i)) j).measure_preimage
      (measurable _ _).nullMeasurableSet,Fin.sum_univ_succAbove a j]
  exact entrance h (fun i => ha (j.succAbove i)) ht

theorem inactive (ha : ∀ i, 0 ≤ a i) (ht : 0 ≤ t) (hK : ∑ i, a i = 0) :
    (clocks a).real (none a t) = 1 ∧ (clocks a).real (winner a j t) = 0 := by
  rw [gain a j ha ht,no_event_real ha ht,hK]
  simp

theorem odds (ha : ∀ i, 0 ≤ a i) (ht : 0 < t) (i : Fin (n+1)) (hi : 0 < a i) :
    (clocks a).real (winner a j t) / (clocks a).real (winner a i t) = a j / a i := by
  have hk : 0 < ∑ j, a j := Finset.sum_pos' (fun j _ => ha j) ⟨i,Finset.mem_univ _,hi⟩
  have hh : 0 < 1-exp (-((∑ i, a i)*t)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by exact neg_neg_of_pos (mul_pos hk ht)))
  rw [gain a j ha ht.le,gain a i ha ht.le]
  field_simp

end RenewableSelfRevision.Boundary.Clock
