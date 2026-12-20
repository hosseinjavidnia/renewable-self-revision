import RenewableSelfRevision.Predictor.Poisson
import RenewableSelfRevision.Formation.Assembly
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

open Set Real Filter Topology RenewableSelfRevision.Predictor RenewableSelfRevision.Formation
noncomputable section
namespace RenewableSelfRevision.Hardware

/-- Conditional no-capture probability after n incident grains is
(1-a)^n. Capping the number of admitted trials replaces n by min n m. -/
def rough (x a : ℝ) (m : ℕ) :=
  ∑' n : ℕ, poisson x n * (1-(1-a)^(min n m))

variable {a x X : ℝ} {m : ℕ}

theorem uncapped (x a : ℝ) :
    HasSum (fun n : ℕ => poisson x n * (1-(1-a)^n)) (occupied a x) := by
  have hh := (NormedSpace.expSeries_div_hasSum_exp ℝ (x*(1-a))).mul_left (exp (-x))
  rw [← Real.exp_eq_exp_ℝ,←exp_add,show -x + x*(1-a) = -(a*x) by ring] at hh
  refine ((poisson_sum x).sub hh).congr_fun fun n => ?_
  rw [poisson,mul_pow]
  ring

theorem oneOnly (x a : ℝ) : rough x a 1 = a*(1-exp (-x)) := by
  have h := (poisson_sum x).summable.mul_left a
  have hh := (hasSum_nat_add_iff' 1).mpr ((poisson_sum x).mul_left a)
  have he : HasSum (fun n : ℕ => poisson x n * (1-(1-a)^(min n 1))) (a*(1-exp (-x))) := by
    rw [←hasSum_nat_add_iff' 1,Finset.sum_range_one]
    simp only [Finset.sum_range_one,poisson,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,
      mul_one] at hh
    simp only [min_eq_left (show 0 ≤ (1:ℕ) by decide),pow_zero,sub_self,mul_zero,sub_zero]
    rw [mul_sub,mul_one]
    refine hh.congr_fun fun n => ?_
    rw [min_eq_right (by omega),pow_one,sub_sub_cancel,mul_comm]
    rfl
  exact he.tsum_eq

theorem capped (ha : a ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) (hm : 1 ≤ m) :
    a*(1-exp (-x)) ≤ rough x a m ∧ rough x a m ≤ occupied a x := by
  have hu := sub_nonneg.mpr ha.2
  have hv := sub_le_self 1 ha.1
  have hs (d : ℕ) : Summable (fun n : ℕ => poisson x n * (1-(1-a)^(min n d))) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (poisson_nn hx _)
      (sub_nonneg.mpr (pow_le_one₀ hu hv))) (fun n => mul_le_of_le_one_right
      (poisson_nn hx _) (sub_le_self _ (pow_nonneg hu _))) (poisson_sum x).summable
  rw [←oneOnly, ←(uncapped x a).tsum_eq]
  exact ⟨(hs 1).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (sub_le_sub_left
    (pow_le_pow_of_le_one hu hv (min_le_min_left n hm)) _) (poisson_nn hx n)) (hs m),
    (hs m).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (sub_le_sub_left
      (pow_le_pow_of_le_one hu hv (min_le_left n m)) _) (poisson_nn hx n)) (uncapped x a).summable⟩

theorem secant (hx : x ∈ Ioc (0:ℝ) X) : (1-exp (-X))/X ≤ (1-exp (-x))/x := by
  obtain ⟨h,hx⟩ := hx
  have hX := h.trans_le hx
  have ht := convexOn_exp.2 (Set.mem_univ (-X)) (Set.mem_univ (0:ℝ))
    (div_nonneg h.le hX.le) (sub_nonneg.mpr ((div_le_one hX).mpr hx))
    (add_sub_cancel ..)
  simp only [smul_eq_mul,mul_zero,add_zero,exp_zero,mul_one,mul_neg,div_mul_cancel₀ _ hX.ne'] at ht
  rw [div_le_div_iff₀ hX h]
  field_simp at ht
  linarith

theorem factorial_bound (hx : 0 ≤ x) (m : ℕ) :
    ∑' n, poisson x (n+m) ≤ x^m/m.factorial := by
  have hs := (hasSum_nat_add_iff' m).mpr (poisson_sum x)
  have hh := (poisson_sum x).mul_right (x^m/m.factorial)
  rw [one_mul] at hh
  rw [←hh.tsum_eq]
  refine hs.summable.tsum_le_tsum ?_ hh.summable
  intro n
  have hl : n.factorial * m.factorial ≤ (n+m).factorial := by
    rw [← Nat.add_choose_mul_factorial_mul_factorial, mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))
  simp only [poisson,pow_add,mul_assoc,div_mul_div_comm]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by exact_mod_cast hl)) (exp_pos _).le

end RenewableSelfRevision.Hardware


namespace RenewableSelfRevision.Hardware

variable {l h a x X : ℝ} {m : ℕ}

theorem rough_bounds (hl : 0 < l) (ha : a ∈ Icc l h) (hh : h ≤ 1) (hx : x ∈ Ioc (0:ℝ) X)
    (hm : 1 ≤ m) :
    l*exp (-X)*x ≤ l*((1-exp (-X))/X)*x ∧ l*((1-exp (-X))/X)*x ≤ rough x a m ∧
    rough x a m ≤ h*x ∧ exp (-(h*X)) ≤ 1 - rough x a m := by
  have hc := capped (show a ∈ Icc (0:ℝ) 1 from ⟨hl.le.trans ha.1,ha.2.trans hh⟩) hx.1.le hm
  have he := adhesion hl ha (show x ∈ Icc (0:ℝ) X from ⟨hx.1.le,hx.2⟩)
  have hX := hx.1.trans_le hx.2
  have hh' : exp (-X) ≤ (1-exp (-X))/X := by
    rw [le_div_iff₀ hX]
    have hs := mul_le_mul_of_nonneg_right (add_one_le_exp X) (exp_pos (-X)).le
    rw [←exp_add,add_neg_cancel,exp_zero] at hs
    linarith
  refine ⟨mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh' hl.le) hx.1.le,
    le_trans ?_ hc.1,hc.2.trans he.2.1, he.2.2.trans (sub_le_sub_left hc.2 _)⟩
  have hi := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (secant hx) hl.le) hx.1.le
  rw [mul_assoc l ((1-exp (-x))/x),div_mul_cancel₀ _ hx.1.ne'] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right ha.1
    (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx.1.le))))

theorem sharp_cap (hl : 0 < l) (hr : l ≤ h) (hh : h ≤ 1) (hX : 0 < X) (c : ℝ) :
    (∀ a ∈ Icc l h, ∀ x ∈ Ioc (0:ℝ) X, ∀ m : ℕ, 1 ≤ m → l*c*x ≤ rough x a m)
    ↔ c ≤ (1-exp (-X))/X := by
  constructor
  · intro hm
    have hc := hm l ⟨le_rfl,hr⟩ X ⟨hX,le_rfl⟩ 1 le_rfl
    rw [oneOnly,mul_assoc] at hc
    exact (le_div_iff₀ hX).mpr ((mul_le_mul_iff_right₀ hl).mp hc)
  intro h' a ha x hx m hm
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' hl.le) hx.1.le).trans
    (rough_bounds hl ha hh hx hm).2.1

theorem cap_fails : rough 1 (1/10) 1 < 1/10*exp (-(1/10)) := by
  rw [oneOnly,exp_neg 1]
  have hb : (1:ℝ)/3 ≤ (exp 1)⁻¹ := by
    rw [←one_div,div_le_div_iff₀ (by norm_num) (exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  linarith [add_one_le_exp (-(1/10))]

end RenewableSelfRevision.Hardware
