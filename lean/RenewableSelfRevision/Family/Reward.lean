import RenewableSelfRevision.Family.Descent

noncomputable section
namespace RenewableSelfRevision.Family
open Predictor MeasureTheory Filter Set Finset
open scoped Matrix.Norms.Operator Classical
variable {A : Type*} [Fintype A] {Q : Matrix A A ℝ} {a L t : ℝ} {b : A → ℝ}
  {σ : ℝ → A → ℝ}

/-- The missing probability after each clock step is lost to killing.
All source charges and actual state changes are in the same step. -/
def rate (i : A) (M : Matrix A A ℝ) (b : A → ℝ) (σ : ℝ → A → ℝ) (t : ℝ) :=
  ∑ j, M i j * (b j * σ t j)

def reward (i : A) (Q : Matrix A A ℝ) (b : A → ℝ) (σ : ℝ → A → ℝ) (L : ℝ) :=
  ∫ t in Ioc (0:ℝ) L, rate i (flow Q t) b σ t

def benefit (i : A) (b : A → ℝ) (σ : ℝ → A → ℝ) (t : ℝ) : Matrix A A ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun M => rate i M b σ t
    map_add' := by intro x y; simp [rate,add_mul,sum_add_distrib]
    map_smul' := by intro r x; simp [rate,mul_sum,mul_assoc] }

theorem charged (i : A) (Q : Matrix A A ℝ) (ha : 0 < a) (b : A → ℝ)
    (σ : ℝ → A → ℝ) (t : ℝ) :
    HasSum (fun n => poisson (a*t) n * rate i (Step Q a^n) b σ t)
      (rate i (flow Q t) b σ t) := by
  refine ((benefit i b σ t).hasSum (uniformization Q ha t)).congr_fun fun n => ?_
  rw [map_smul,smul_eq_mul]
  rfl

theorem range_rate (i : A) (h : Subkernel Q) (hb : ∀ j, b j ∈ Icc 0 a)
    (hs : ∀ j, σ t j ∈ Icc (0:ℝ) 1) : rate i Q b σ t ∈ Icc 0 a := by
  have ha := (hb i).1.trans (hb i).2
  refine ⟨sum_nonneg (fun j _ => mul_nonneg (h.nn i j) (mul_nonneg (hb j).1 (hs j).1)),?_⟩
  calc
    _ ≤ ∑ j, Q i j * a := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (hb j).1 (hs j).2).trans (hb j).2)
        (h.nn i j)
    _ ≤ _ := by rw [←sum_mul];exact mul_le_of_le_one_left ha (h.rows i)

theorem reward_sum (i : A) (ha : 0 < a) (hq : Subkernel (Step Q a))
    (hb : ∀ j, b j ∈ Icc 0 a) (hm : ∀ j, Measurable (fun t => σ t j))
    (hs : ∀ t ∈ Ioc 0 L, ∀ j, σ t j ∈ Icc (0:ℝ) 1) :
    HasSum (fun n => ∫ t in Ioc (0:ℝ) L, poisson (a*t) n * rate i (Step Q a^n) b σ t)
      (reward i Q b σ L) := by
  refine hasSum_integral_of_dominated_convergence (fun n t => poisson (a*t) n * a)
    ?_ ?_ (Eventually.of_forall (fun t => ((poisson_sum _).mul_right _).summable))
    ?_ (Eventually.of_forall fun t => charged i Q ha b σ t)
  · intro n
    apply Measurable.aestronglyMeasurable
    apply Measurable.mul
    · unfold poisson
      fun_prop
    exact Finset.measurable_fun_sum _ fun j _ =>
      measurable_const.mul (measurable_const.mul (hm j))
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hu := range_rate i (hq.pow n) hb (hs t ht)
    have hv := poisson_nn (mul_nonneg ha.le ht.1.le) n
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hv hu.1)]
    exact mul_le_mul_of_nonneg_left hu.2 hv
  · have hh (t : ℝ) : ∑' n, poisson (a*t) n * a = a := by
      rw [((poisson_sum _).mul_right a).tsum_eq,one_mul]
    simp_rw [hh]
    exact integrable_const _

end RenewableSelfRevision.Family
