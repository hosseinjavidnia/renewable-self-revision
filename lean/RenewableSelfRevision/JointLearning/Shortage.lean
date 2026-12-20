import RenewableSelfRevision.Response.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace RenewableSelfRevision.JointLearning
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Response.Cycles
variable {n N : ℕ} {u z : ℝ}

def shortage (u : ℝ) (N n : ℕ) :=
  ∑ S : Finset (Fin N), if S.card < n then weight u S else 0

theorem schedule (u : ℝ) (hn : n ≤ N) :
    shortage u N n = ∑ j ∈ range n, mass u N j := by
  have he : (Finset.univ : Finset (Finset (Fin N))) =
      (Finset.univ : Finset (Fin N)).powerset := by ext; simp
  rw [shortage,he,sum_powerset,card_univ,Fintype.card_fin]
  have hi (j : ℕ) :
      ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
        (if S.card < n then weight u S else 0) = if j<n then mass u N j else 0 := by
    simpa [nsmul_eq_mul,weight,mass,mul_comm,apply_ite,
      ite_mul,mul_ite] using sum_powersetCard j (Finset.univ : Finset (Fin N))
        (fun k => if k < n then atom u N k else 0)
  simp_rw [hi]
  rw [←sum_filter,show (range (N+1)).filter (fun j => j < n) = range n by
    ext j;simp;omega]

theorem tilted (u : ℝ) (N : ℕ) :
    ∑ j ∈ range (N+1), mass u N j * exp (-(j:ℝ)) =
      (u*exp (-1)+(1-u))^N := by
  rw [add_pow]
  apply sum_congr rfl
  intro j _
  rw [mass,atom,mul_pow,←exp_nat_mul,show (j:ℝ)*(-1) = -(j:ℝ) by ring]
  ring

theorem tilted_upper (hu : u ∈ Set.Icc 0 1) (N : ℕ) :
    (u*exp (-1)+(1-u))^N ≤ exp (-(5*u/8)*N) := by
  have he : exp (-1) ≤ 3/8 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  rw [mul_comm _ (N:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg hu.1 (exp_pos _).le) (sub_nonneg.mpr hu.2))
    (le_trans (by linarith [mul_le_mul_of_nonneg_left he hu.1]) (add_one_le_exp _)) _

theorem shortage_bound (hu : u ∈ Set.Icc 0 1) (hn : n ≤ N) :
    shortage u N n ≤ exp ((n:ℝ)-(5*u/8)*N) := by
  have hi (j : ℕ) : 0 ≤ mass u N j :=
    mul_nonneg (mul_nonneg (pow_nonneg hu.1 _) (pow_nonneg (sub_nonneg.mpr hu.2) _))
      (by positivity)
  have he : shortage u N n * exp (-(n:ℝ)) ≤ exp (-(5*u/8)*N) := by
    rw [schedule u hn,sum_mul]
    refine le_trans ?_ ((tilted u N).trans_le (tilted_upper hu N))
    refine le_trans (sum_le_sum (g:=fun j => mass u N j * exp (-(j:ℝ))) ?_)
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ_of_le hn))
        (fun j _ _ => mul_nonneg (hi j) (exp_pos _).le))
    intro j hj
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (neg_le_neg (by exact_mod_cast (mem_range.mp hj).le))) (hi _)
  rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),←exp_add] at he
  exact he.trans_eq (by congr 1;ring)

theorem enough (hu : u ∈ Set.Icc 0 1) (hz : 0 < z) (hp : z/2 ≤ u)
    (hN : 4*(n:ℝ)/z ≤ N) :
    shortage u N n ≤ exp (-(N*z/16)) ∧ exp (-(N*z/16)) ≤ exp (-(n/4:ℝ)) := by
  rw [div_le_iff₀ hz] at hN
  have hn : n ≤ N := by
    have hh := mul_le_mul_of_nonneg_left (show z ≤ 2 by linarith [hu.2])
      (Nat.cast_nonneg (α:=ℝ) N)
    exact_mod_cast (show (n:ℝ) ≤ N by linarith)
  refine ⟨(shortage_bound hu hn).trans (exp_le_exp.mpr ?_),exp_le_exp.mpr (by linarith)⟩
  linarith [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) N)]

theorem shortage_zero (hu : u ∈ Set.Ioc 0 1) (n : ℕ) :
    Tendsto (fun N => shortage u N n) atTop (𝓝 0) := by
  have hh : Tendsto (fun N : ℕ => exp (-(N*u/16))) atTop (𝓝 0) := by
    apply tendsto_exp_atBot.comp
    exact tendsto_neg_atTop_atBot.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const hu.1
      |>.atTop_div_const (by norm_num : (0:ℝ)<16))
  refine squeeze_zero' ?_ ?_ hh
  · filter_upwards with N
    apply sum_nonneg
    intro S _
    split
    · exact mul_nonneg (pow_nonneg hu.1.le _) (pow_nonneg (sub_nonneg.mpr hu.2) _)
    exact le_rfl
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (4*(n:ℝ)/u))] with N hN
  exact (enough ⟨hu.1.le,hu.2⟩ hu.1 (by linarith [hu.1]) hN).1

end RenewableSelfRevision.JointLearning

