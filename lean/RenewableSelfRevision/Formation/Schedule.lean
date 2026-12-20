import RenewableSelfRevision.Learning.Witness
import RenewableSelfRevision.Renewal.Kernels

open Real Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace RenewableSelfRevision.Formation

/-- Slot density for one specified jump at t and no other jump in the
remaining slot. The two competing total hazards can differ. -/
def oneJump (k a b d : ℝ) :=
  ∫ t in (0:ℝ)..d, k * exp (-a*t) * exp (-b*(d-t))

theorem slot {k a b d r R : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hk : r ≤ k) (ha : a ≤ R) (hb : b ≤ R) :
    r*d*exp (-R*d) ≤ oneJump k a b d := by
  calc
    _ = ∫ _ in (0:ℝ)..d, r * exp (-R*d) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      ring
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on hd intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro t ht
      rw [mul_assoc, ← exp_add]
      exact mul_le_mul hk (exp_le_exp.mpr (by
        linarith [mul_le_mul_of_nonneg_right ha ht.1,
          mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ht.2)]))
        (exp_pos _).le (hr.trans hk)

/-- Probability of the prescribed continuation after a productive report.
Subsequent realized clocks must respect the same bounds. Deterministic
guarded closures are absorbed into the admissible terminal case. -/
inductive Route (r R δ : ℝ) : ℕ → ℝ → ℝ → Prop
  | finish : Route r R δ 0 0 1
  | jump {n w p k a b} (hk : r ≤ k) (ha : a ≤ R) (hb : b ≤ R)
      (rest : Route r R δ n w p) :
      Route r R δ (n+1) w (oneJump k a b δ * p)
  | wait {n w p c t} (hc : c ≤ R) (ht : 0 ≤ t) (rest : Route r R δ n w p) :
      Route r R δ n (t+w) (exp (-c*t)*p)

theorem Route.bound {n : ℕ} {r R δ w p : ℝ} (h : Route r R δ n w p)
    (hr : 0 < r) (hd : 0 < δ) :
    (r*δ*exp (-R*δ))^n * exp (-R*w) ≤ p := by
  induction h with
  | finish => simp
  | jump hk ha hb _ ih =>
    rw [pow_succ', mul_assoc]
    have h := slot hd.le hr.le hk ha hb
    exact mul_le_mul h ih (by positivity) (le_trans (by positivity) h)
  | wait hc ht _ ih =>
    rw [mul_add, exp_add, mul_left_comm]
    exact mul_le_mul (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hc) ht)) ih (by positivity) (exp_pos _).le

variable {S : Type} [MeasurableSpace S]

theorem finite_handoffs (μ : Measure S) (J : Kernel S S)
    (ready : Bool → Set S) (hme : ∀ i, MeasurableSet (ready i))
    {u r R δ w : ℝ} {L : ℕ} (hu : 0 < u) (hr : 0 < r) (hd : 0 < δ)
    (h : ∀ i, ∀ x ∈ ready i, ∃ p, Route r R δ L w p ∧
        ENNReal.ofReal (u/2 * p) ≤ J x (ready (!i)))
    (i : Bool) (hi : 0 < μ (ready i)) (m : ℕ) :
    let a := ENNReal.ofReal (u/2 * ((r*δ*exp (-R*δ))^L * exp (-R*w)))
    0 < a^m * μ (ready i) ∧
    a^m * μ (ready i) ≤ Renewal.advance (List.replicate m J) μ (ready ((fun b => !b)^[m] i)) := by
  intro a
  have ha : 0 < a := ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨ENNReal.mul_pos (pow_ne_zero m ha.ne') hi.ne', ?_⟩
  have h1 : ∀ b, ∀ x ∈ ready b, a ≤ J x (ready (!b)) := by
    intro b x hx
    obtain ⟨p,hp,hj⟩ := h b x hx
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hp.bound hr hd) (by positivity))).trans hj
  clear hi
  induction m generalizing μ i with
  | zero => simp [Renewal.advance]
  | succ m ih =>
    rw [List.replicate_succ, Renewal.advance, Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (mul_le_mul' le_rfl (Renewal.one_step_lower μ J (hme i) (hme (!i))
      (h1 i))).trans (ih _ _)

end RenewableSelfRevision.Formation
