import RenewableSelfRevision.Learning.Calibration
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set Real Topology Filter
open scoped NNReal

noncomputable section

namespace RenewableSelfRevision.Learning

variable {Ω : Type*} {m : MeasurableSpace Ω}
  {μ : Measure Ω} {F : Filtration ℝ≥0 m}

/-- In one constant-rate dwell, the selected channels ring at total rate a,
all channels together ring at rate r, and the next planned interruption is d
time units away. The final term retains the full censored waiting time. -/
def raceValue (r a d : ℝ) (g : ℝ → ℝ → ℝ) :=
  (∫ u in (0:ℝ)..d, (a * g 1 (a*u) + (r-a) * g 0 (a*u)) * exp (-(r*u))) +
    g 0 (a*d) * exp (-(r*d))

theorem race_centered (r a d : ℝ) : raceValue r a d (fun m c => m-c) = 0 := by
  let f := fun u : ℝ => a*u*exp (-(r*u))
  let p := fun u : ℝ => (a * (1-a*u) + (r-a) * (0-a*u)) * exp (-(r*u))
  have hd : ∀ u, HasDerivAt f (p u) u := by
    intro u
    convert ((hasDerivAt_id u).const_mul a).mul
      (((hasDerivAt_id u).const_mul r).neg.exp) using 1
    simp only [p, id_eq, Pi.neg_apply]
    ring
  have he : (∫ u in (0:ℝ)..d, p u) = f d - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((show Continuous p by unfold p; fun_prop).intervalIntegrable _ _)
  change (∫ u in (0:ℝ)..d, p u) + (0-a*d)*exp (-(r*d)) = 0
  rw [he]
  unfold f
  ring

/-- Law of successive dwell intervals in a deterministic observation window.
The functions mark and cost are the contribution to count and integrated rate.
The full distribution of those two random variables is specified on every
dwell, with random parameters known before that dwell. -/
structure DwellLaw (μ : Measure Ω) (F : Filtration ℝ≥0 m) (s : ℝ≥0)
    (M C : Ω → ℝ) where
  mark : ℕ → Ω → ℝ
  cost : ℕ → Ω → ℝ
  total : ℕ → Ω → ℝ
  selected : ℕ → Ω → ℝ
  duration : ℕ → Ω → ℝ
  rates : ∀ n ω, 0 ≤ selected n ω ∧ selected n ω ≤ total n ω ∧ 0 ≤ duration n ω
  mmark : ∀ n, Measurable (mark n)
  mcost : ∀ n, Measurable (cost n)
  pos : ∀ n ω, 0 ≤ mark n ω ∧ 0 ≤ cost n ω
  cap : ℝ
  bounded : ∀ n ω, ∑ i ∈ Finset.range n, (mark i ω + cost i ω) ≤ cap
  finish : ∀ ω, ∀ᶠ n in atTop, ∑ i ∈ Finset.range n, mark i ω = M ω ∧
    ∑ i ∈ Finset.range n, cost i ω = C ω
  law : ∀ n, ∀ A : Set Ω, MeasurableSet[F s] A →
    ∀ H : Ω → ℝ, Measurable[F s] H → (∃ B : ℝ, ∀ ω, |H ω| ≤ B) →
    ∀ g : ℝ → ℝ → ℝ, Continuous (Function.uncurry g) →
      ∫ ω in A, H ω * g (mark n ω) (cost n ω) ∂μ =
      ∫ ω in A, H ω * raceValue (total n ω) (selected n ω) (duration n ω) g ∂μ

variable {s : ℝ≥0} {M C : Ω → ℝ}

theorem dwell_sum_bound (D : DwellLaw μ F s M C) (n : ℕ) (ω : Ω) :
    |∑ i ∈ Finset.range n, (D.mark i ω - D.cost i ω)| ≤ D.cap := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans (D.bounded n ω))
  intro i _
  rw [abs_le]
  obtain ⟨hl,hr⟩ := D.pos i ω
  constructor <;> linarith

theorem dwell_term_bound (D : DwellLaw μ F s M C) (n : ℕ) (ω : Ω) :
    |D.mark n ω - D.cost n ω| ≤ D.cap := by
  have hh := D.bounded (n+1) ω
  rw [Finset.sum_range_succ] at hh
  have hpos : 0 ≤ ∑ i ∈ Finset.range n, (D.mark i ω + D.cost i ω) :=
    Finset.sum_nonneg fun i _ => add_nonneg (D.pos i ω).1 (D.pos i ω).2
  rw [abs_le]
  obtain ⟨hl,hr⟩ := D.pos n ω
  constructor <;> linarith

theorem dwell_compensator [IsFiniteMeasure μ] (D : DwellLaw μ F s M C)
    (A : Set Ω) (hA : MeasurableSet[F s] A) (H : Ω → ℝ)
    (hH : Measurable[F s] H) (hB : ∃ B : ℝ, ∀ ω, |H ω| ≤ B) :
    ∫ ω in A, H ω * (M ω - C ω) ∂μ = 0 := by
  let V := fun i ω => H ω * (D.mark i ω - D.cost i ω)
  let Y := fun n ω => ∑ i ∈ Finset.range n, V i ω
  obtain ⟨B,hbound⟩ := hB
  have hb : ∀ i, Integrable (V i) (μ.restrict A) := by
    intro i
    refine Integrable.of_bound (((hH.mono (F.le s) le_rfl).mul
      ((D.mmark i).sub (D.mcost i))).aestronglyMeasurable) (|B| * D.cap)
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hbound ω).trans (le_abs_self B)) (dwell_term_bound D i ω)
      (abs_nonneg _) (abs_nonneg _)
  have he : ∀ n, ∫ ω in A, Y n ω ∂μ = 0 := by
    intro n
    unfold Y
    rw [integral_finset_sum _ (fun i _ => hb i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hl := D.law i A hA H hH ⟨B,hbound⟩ (fun u v => u-v)
      (by unfold Function.uncurry; fun_prop)
    simpa [V, race_centered] using hl
  have ht := tendsto_integral_of_dominated_convergence (μ := μ.restrict A)
    (F := Y) (f := fun ω => H ω * (M ω - C ω)) (fun _ => |B| * D.cap)
    (fun n => (integrable_finset_sum (Finset.range n) (fun i _ => hb i)).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall fun ω => by
      unfold Y V
      rw [← Finset.mul_sum, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul ((hbound ω).trans (le_abs_self B)) (dwell_sum_bound D n ω)
        (abs_nonneg _) (abs_nonneg _))
    (Eventually.of_forall fun ω => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [D.finish ω] with n hn
      unfold Y V
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hn.1, hn.2])
  simp_rw [he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds



structure ObservedClock (μ : Measure Ω) (F : Filtration ℝ≥0 m) where
  M : ℝ≥0 → Ω → ℝ
  C : ℝ≥0 → Ω → ℝ
  N : ℝ
  K : ℝ
  nonneg_K : 0 ≤ K
  cap : ∀ t ω, M t ω ≤ N
  M0 : ∀ ω, M 0 ω = 0
  C0 : ∀ ω, C 0 ω = 0
  monoM : Monotone M
  monoC : Monotone C
  drift : ∀ s t : ℝ≥0, s ≤ t → ∀ ω, C t ω - C s ω ≤ K * ((t:ℝ) - s)
  jump : ∀ t ω, ∃ d : ℝ, 0 < d ∧ ∀ u v : ℝ≥0, u ≤ v → v ≤ t → (v:ℝ) - u < d →
    M v ω - M u ω = 0 ∨ M v ω - M u ω = 1
  right : ∀ t ω, ContinuousWithinAt (fun u => M u ω) (Ici t) t
  am : Adapted F M
  ac : Adapted F C
  windows : ∀ s t : ℝ≥0, s ≤ t →
    DwellLaw μ F s (fun ω => M t ω - M s ω) (fun ω => C t ω - C s ω)

/-- The physical dwell-time law implies the predictable test identity. -/
def fromDwell [IsFiniteMeasure μ] (D : ObservedClock μ F) : Register μ F where
  M := D.M
  C := D.C
  N := D.N
  K := D.K
  nonneg_K := D.nonneg_K
  cap := D.cap
  M0 := D.M0
  C0 := D.C0
  monoM := D.monoM
  monoC := D.monoC
  drift := D.drift
  jump := D.jump
  right := D.right
  am := D.am
  ac := D.ac
  comp := fun s t hst => dwell_compensator (D.windows s t hst)

theorem measured_clock [IsProbabilityMeasure μ] (D : ObservedClock μ F)
    {α z : ℝ} (hα : 0 < α) (hz : 0 < z) :
    μ.real {ω | ∃ t, D.C t ω ∉ interval z (log (2/α)) (D.M t ω)} ≤ α := by
  refine (register_error (fromDwell D) hz (log (2/α))).trans ?_
  rw [exp_log (by positivity)]
  exact le_of_eq (by field_simp)

/-- A positive channel can be selected on precisely those dwell periods on which
the protected register both counted its events and added its exposure. -/
theorem dwell_sum_rate {n : ℕ} (p w τ : ℕ → ℝ) (k b : ℝ) :
    (∑ i ∈ Finset.range n, (k*p i + b*w i)*τ i) =
    k*(∑ i ∈ Finset.range n, p i*τ i) + b*(∑ i ∈ Finset.range n, w i*τ i) := by
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

theorem common_dwell_rate {n : ℕ} (p w τ : ℕ → ℝ) (k b : ℝ) :
    (∑ i ∈ Finset.range n, (k*(p i*w i) + b*(p i*w i))*τ i) =
    (k+b)*(∑ i ∈ Finset.range n, p i*w i*τ i) := by
  simp_rw [← add_mul, mul_assoc (k+b)]
  exact (Finset.mul_sum _ _ _).symm

theorem excess_rate_iff {k b p w : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hp : p = 0 ∨ p = 1) (hw : w = 0 ∨ w = 1) :
    (k+b)*(p*w) ≤ k*p+b*w ∧ ((k+b)*(p*w) = k*p+b*w ↔ p = w) := by
  rcases hp with rfl | rfl <;> rcases hw with rfl | rfl <;> norm_num <;> constructor <;> linarith

end RenewableSelfRevision.Learning

