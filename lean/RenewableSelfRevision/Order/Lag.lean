import RenewableSelfRevision.Markov.Corrected
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stationary lag covariance for finite Markov edge laws

The centred Poisson corrector collects all lags in the triangular Cesàro
sense. The two orientations of a cross covariance need not agree. The
calculation requires neither aperiodicity nor reversibility.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law Finset Filter Topology
open scoped Classical

variable {S A : Type*} [Fintype S] [Fintype A] (Q : Law S A) (o : S)
    (X Y : S → A → ℝ)

def cross : ℝ := Q.mean o (fun i => ∑ a, Q.p i a * (X i a * Y i a))

def follow : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun f := Q.mean o (fun i => ∑ a, Q.p i a * (X i a * f (Q.dest i a)))
  map_add' f g := by
    simp only [mean_weight, Pi.add_apply, mul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [mean_weight, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring

def lag (k : ℕ) := follow Q o X (Q.avg^[k] (Q.row Y))

abbrev pot := Q.corrector o (Q.row X)

theorem pot_zero : Q.mean o (pot Q o X) = 0 := by
  simpa only [mean_weight,center,smul_eq_mul] using Q.corrector_center o (Q.row X)

theorem pot_equation (h : Q.center o (Q.row X) = 0) :
    Q.row X = pot Q o X - Q.avg (pot Q o X) := by
  funext i
  have e := Q.correct_centered o h i
  simp only [pot, Pi.sub_apply, row, avg, smul_eq_mul] at ⊢
  simp only [correct, row, smul_eq_mul, mul_sub,mul_add,sum_sub_distrib,
    sum_add_distrib,← sum_mul,Q.total,one_mul] at e
  linarith

theorem corrected_cross_row (hx : Q.center o (Q.row X) = 0)
    (hy : Q.center o (Q.row Y) = 0) (i : S) :
    (∑ a, Q.p i a * (Q.correct o X i a * Q.correct o Y i a)) =
      (∑ a, Q.p i a * (X i a * Y i a)) +
      (∑ a, Q.p i a * (X i a * pot Q o Y (Q.dest i a))) +
      (∑ a, Q.p i a * (Y i a * pot Q o X (Q.dest i a))) +
      Q.avg (fun j => pot Q o X j * pot Q o Y j) i - pot Q o X i * pot Q o Y i := by
  let u := pot Q o X
  let v := pot Q o Y
  have e : (∑ a, Q.p i a * (Q.correct o X i a * Q.correct o Y i a)) +
      Q.row (Q.correct o X) i * v i + Q.row (Q.correct o Y) i * u i +
      (∑ a, Q.p i a) * (u i * v i) =
      (∑ a, Q.p i a * (X i a * Y i a)) +
      (∑ a, Q.p i a * (X i a * v (Q.dest i a))) +
      (∑ a, Q.p i a * (Y i a * u (Q.dest i a))) +
      Q.avg (fun j => u j * v j) i := by
    simp only [avg,row,smul_eq_mul,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    simp only [u,v,pot,correct]
    ring
  rw [Q.correct_centered o hx,Q.correct_centered o hy,Q.total,
    one_mul,zero_mul,zero_mul,add_zero,add_zero] at e
  exact eq_sub_iff_add_eq.mpr e

theorem corrected_cross (hx : Q.center o (Q.row X) = 0)
    (hy : Q.center o (Q.row Y) = 0) :
    cross Q o (Q.correct o X) (Q.correct o Y) =
      cross Q o X Y + follow Q o X (pot Q o Y) + follow Q o Y (pot Q o X) := by
  let f := fun j => pot Q o X j * pot Q o Y j
  have h := Q.invariant o f
  simp only [mean_weight] at h
  simp only [cross,follow,LinearMap.coe_mk,AddHom.coe_mk,mean_weight,
    corrected_cross_row Q o X Y hx hy,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  unfold f at h
  linarith

omit [Fintype S] in
theorem avg_sub (u v : S → ℝ) (k : ℕ) :
    Q.avg^[k] (u - v) = Q.avg^[k] u - Q.avg^[k] v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',Function.iterate_succ_apply']
    funext j
    simp [avg,mul_sub,sum_sub_distrib]

theorem lag_sum (hy : Q.center o (Q.row Y) = 0) (n : ℕ) :
    (∑ k ∈ range n, lag Q o X Y k) =
      follow Q o X (pot Q o Y) - follow Q o X (Q.avg^[n] (pot Q o Y)) := by
  refine Eq.trans ?_ (sum_range_sub' (fun k => follow Q o X (Q.avg^[k] (pot Q o Y))) n)
  refine sum_congr rfl fun k _ => ?_
  rw [lag,pot_equation Q o Y hy,avg_sub,map_sub,Function.iterate_succ_apply]

theorem lag_double_sum (hy : Q.center o (Q.row Y) = 0) (n : ℕ) :
    (∑ m ∈ range n, ∑ k ∈ range m, lag Q o X Y k) =
      n * follow Q o X (pot Q o Y) -
        follow Q o X (Q.solve o (pot Q o Y) - Q.avg^[n] (Q.solve o (pot Q o Y))) := by
  let v := Q.solve o (pot Q o Y)
  have he : pot Q o Y = v - Q.avg v := by
    funext i
    simpa [v,pot_zero] using (Q.poisson o (pot Q o Y) i).symm
  simp_rw [lag_sum Q o X Y hy, sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  congr 1
  rw [← map_sum]
  congr 1
  change _ = v - Q.avg^[n] v
  refine Eq.trans ?_ (sum_range_sub' (fun k => Q.avg^[k] v) n)
  refine sum_congr rfl fun k _ => ?_
  rw [he,avg_sub,Function.iterate_succ_apply]

omit [Fintype S] in
theorem avg_bounded {u : S → ℝ} {M : ℝ} (h : ∀ i, |u i| ≤ M) (n : ℕ) :
    ∀ i, |Q.avg^[n] u i| ≤ M := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro i
    exact abs_le.mpr ⟨Q.avg_lower (fun j => (abs_le.mp (ih j)).1) i,
      Q.avg_upper (fun j => (abs_le.mp (ih j)).2) i⟩

theorem scaled_remainder (u : S → ℝ) :
    Tendsto (fun n : ℕ => follow Q o X (u - Q.avg^[n] u) / (n:ℝ)) atTop (𝓝 0) := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => |u j|) ⟨o,mem_univ _⟩
  let M := |u j|
  have hm : ∀ i, |u i| ≤ M := fun i => hj i (mem_univ _)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ • (u - Q.avg^[n] u)) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_natCast_atTop_atTop.const_div_atTop (-2*M))
      (tendsto_natCast_atTop_atTop.const_div_atTop (2*M)) ?_ ?_
    · intro n
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (by
        linarith [(abs_le.mp (hm i)).1,(abs_le.mp (avg_bounded Q hm n i)).2]) (by positivity)
    · intro n
      simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,← div_eq_inv_mul]
      exact div_le_div_of_nonneg_right (by
        linarith [(abs_le.mp (hm i)).2,(abs_le.mp (avg_bounded Q hm n i)).1]) (by positivity)
  have hh := ((follow Q o X).continuous_of_finiteDimensional.tendsto 0).comp ht
  simpa only [Function.comp_def,map_smul,smul_eq_mul,← div_eq_inv_mul,map_zero] using hh

theorem lag_limit (hy : Q.center o (Q.row Y) = 0) :
    Tendsto (fun n : ℕ => (∑ m ∈ range n, ∑ k ∈ range m, lag Q o X Y k) / (n:ℝ))
      atTop (𝓝 (follow Q o X (pot Q o Y))) := by
  let c := follow Q o X (pot Q o Y)
  have ht := (tendsto_const_nhds (x := c)).sub
    (scaled_remainder Q o X (Q.solve o (pot Q o Y)))
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [lag_double_sum Q o X Y hy,sub_div,mul_div_cancel_left₀ _ (by positivity)]

theorem covariance_cesaro (hx : Q.center o (Q.row X) = 0)
    (hy : Q.center o (Q.row Y) = 0) :
    Tendsto (fun n : ℕ =>
      cross Q o X Y +
      (∑ m ∈ range n, ∑ k ∈ range m, lag Q o X Y k) / (n:ℝ) +
      (∑ m ∈ range n, ∑ k ∈ range m, lag Q o Y X k) / (n:ℝ))
      atTop (𝓝 (cross Q o (Q.correct o X) (Q.correct o Y))) := by
  rw [corrected_cross Q o X Y hx hy]
  exact (tendsto_const_nhds.add (lag_limit Q o X Y hy)).add (lag_limit Q o Y X hx)

end RenewableSelfRevision.Order
