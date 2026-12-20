import RenewableSelfRevision.Commit.Selection
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Predictor
namespace Anchor
variable {C x h e r : ℝ}

def rate (x : ℝ) := 50+x*node 0 x
def test (x : ℝ) := 2*repair (rate x) 1 2
def margin (C x : ℝ) := C*test x-1

theorem near (hx : |x| ≤ 1/2) : rate x = 50+x := by
  have he : node 0 x = 1 := (bump 0).one_of_mem_closedBall
    (by rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]; exact hx)
  simp [rate,he]

theorem legal (x : ℝ) : 0 < rate x := by
  by_cases h : 1 ≤ |x|
  · have hh := remote (c:=0) (z:=x) (by rwa [dist_zero_right,Real.norm_eq_abs])
    simp [rate,hh]
  have ha : |node 0 x| ≤ 1 := (abs_of_nonneg ((bump 0).nonneg)).trans_le ((bump 0).le_one)
  have he : |x*node 0 x| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (not_le.mp h).le (abs_nonneg _) ha
  unfold rate;linarith [(abs_le.mp he).1]

theorem regular : ContDiff ℝ 3 test := by
  have hr : ContDiff ℝ 3 rate := by
    have hc : ContDiff ℝ 3 (node 0) := (bump 0).contDiff
    unfold rate;fun_prop
  have he : test = fun x => 2 * (rate x/(rate x+1) * (1-Real.exp (-((rate x+1)*2)))) := by
    funext x;rw [test,repair_eq _ _ _ (by linarith [legal x])]
  rw [he]
  have hh (x : ℝ) : rate x+1 ≠ 0 := by linarith [legal x]
  fun_prop (disch:=assumption)

theorem true_row : 0 < deriv test 0 := by
  obtain ⟨a,ha,hd⟩ := protected_row (k:=50) (h:=1) (t:=2) (C:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he : HasDerivAt (fun x : ℝ => 50+x) 1 0 :=
    (hasDerivAt_id' 0).const_add 50
  have hf := hd.comp_of_eq 0 he (by simp)
  have hh : HasDerivAt test a 0 := by
    have ht := hf.add_const 1
    simp only [mul_one] at ht
    apply ht.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1/2)] with x hx
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at hx
    simp [test,near hx.le]
  rwa [hh.deriv]

theorem entire (C : ℝ) : ContDiff ℝ 3 (margin C) :=
  (contDiff_const.mul regular).sub contDiff_const

theorem slope (C : ℝ) : deriv (margin C) 0 = C * deriv test 0 := by
  have h := (regular.differentiable (by norm_num)) 0
  exact ((h.hasDerivAt.const_mul C).sub_const 1).deriv

theorem scale :
    ∃ M : ℕ, ∀ C ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (-(1:ℝ)) 1,
      |iteratedDeriv 3 (margin C) x| ≤ M := by
  obtain ⟨m,hm⟩ := (isCompact_Icc (a:=-(1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (regular.continuous_iteratedDeriv 3 (by norm_num)).continuousOn
  obtain ⟨N,hN⟩ := exists_nat_gt m
  refine ⟨N,?_⟩
  intro C hc x hx
  have h1 : margin C = fun y => (-1:ℝ) + C * test y := by funext y;unfold margin;ring
  rw [h1,iteratedDeriv_const_add (by norm_num : 0 < 3),
      iteratedDeriv_const_mul (regular.contDiffAt (x:=x))]
  rw [abs_mul,abs_of_nonneg hc.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc.2).trans
    ((Real.norm_eq_abs _).symm.trans_le ((hm x hx).trans hN.le))

end Anchor
end RenewableSelfRevision.Commit
