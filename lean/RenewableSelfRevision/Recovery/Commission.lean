import RenewableSelfRevision.Recovery.Stabilizer
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open MeasureTheory RenewableSelfRevision.Predictor
open scoped ENNReal
variable {α τ : ℝ} {n : ℕ}
namespace Tape
namespace Initial
open RenewableSelfRevision.Commit Pace
variable (h : Setup n ε α τ)

structure Fixture where
  step : ℚ
  floor : ℚ
  hp : 0 < (step:ℝ)
  hs : 0 < (floor:ℝ)
  width : (step:ℝ) < 1/2
  arms : ∀ i, f h i step ∈ Ioo (0:ℝ) 1 ∧ f h i (-step) ∈ Ioo (0:ℝ) 1
  bound : ∀ i, 4*floor < deriv (f h i) 0 ∧
    |Gauge.central (f h i) step-deriv (f h i) 0| < floor

theorem neutral : Nonempty (Fixture h) := by
  obtain ⟨q,hq,hn⟩ := exists_rat_btwn (show (0:ℝ) <
      min (deriv (f h .catalyst) 0) (deriv (f h .exchange) 0)/4 from div_pos (lt_min
        (range h .catalyst).2.2.1 (range h .exchange).2.2.1) (by norm_num))
  have hs : ∀ i, 4*q < deriv (f h i) 0 := by
    obtain ⟨hl,hu⟩ := lt_min_iff.mp ((lt_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp hn)
    intro i;cases i <;>linarith
  have he (i : Plant) : ∀ᶠ x in 𝓝[>] (0:ℝ), (f h i x ∈ Ioo (0:ℝ) 1 ∧
      f h i (-x) ∈ Ioo (0:ℝ) 1) ∧ |Gauge.central (f h i) x-deriv (f h i) 0| < q := by
    obtain ⟨hl,_,_,hd⟩ := range h i
    have hh := hd.continuousAt.eventually (isOpen_Ioo.mem_nhds
      (show f h i 0 ∈ Ioo (0:ℝ) 1 from ⟨by linarith [hl.1],hl.2⟩))
    have hv : Tendsto (fun h : ℝ => -h) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).neg
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds,hv.eventually hh,
      (Gauge.converge hd).eventually (Metric.ball_mem_nhds _ hq)] with y h h' hg
    exact ⟨⟨h,h'⟩,by simpa [Metric.mem_ball,Real.dist_eq] using hg⟩
  obtain ⟨u,hu,hh⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp ((he .catalyst).and (he .exchange)))
  obtain ⟨x,h₀,h₁⟩ := exists_rat_btwn (lt_min hu (by norm_num : (0:ℝ)<1/2))
  obtain ⟨h₂,h₃⟩ := lt_min_iff.mp h₁
  obtain ⟨ha,hb⟩ := hh (y:=(x:ℝ)) (by rw [Real.dist_eq,sub_zero,abs_of_pos h₀];exact h₂) h₀
  refine ⟨x,q,h₀,hq,h₃,fun i => ?_,fun i => ⟨hs i,?_⟩⟩
  · cases i;exact ha.1;exact hb.1
  cases i;exact ha.2;exact hb.2

namespace Fixture
variable {h} (g : Fixture h)

def jobs (i : Plant) : Fin 5 → ℝ :=
  ![f h i 0,cut h i,1-f h i 0,f h i g.step,f h i (-g.step)]

theorem law (i : Plant) (j : Fin 5) : g.jobs i j ∈ Icc (0:ℝ) 1 := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,_⟩ := range h i
  obtain ⟨⟨h₅,h₆⟩,⟨h₇,h₈⟩⟩ := g.arms i
  fin_cases j <;>norm_num [jobs] <;>constructor <;>linarith

def tests (i : Plant) (j : Fin 5) := Trial.flip (g.jobs i j) (g.law i j)

def threshold := min 0.008 ((g.step:ℝ)*g.floor)
theorem ht : 0 < g.threshold := lt_min (by norm_num) (mul_pos g.hp g.hs)
def slope (x : Fin 5 → ℝ) := (x 3-x 4)/(2*g.step)
def pass (x : Fin 5 → ℝ) :=
  x 1+0.07 < x 0 ∧ x 2 + 0.009 < 0.20 ∧ 2*g.floor < g.slope x

theorem succeeds (i : Plant) {x : Fin 5 → ℝ}
    (hx : ∀ j, |x j-g.jobs i j| ≤ g.threshold) :
    g.pass x ∧ |g.slope x-deriv (f h i) 0| < 2*g.floor := by
  have he (j) := (abs_le.mp (hx j))
  have hl : g.threshold ≤ 0.008 := min_le_left ..
  have hu : g.threshold ≤ (g.step:ℝ)*g.floor := min_le_right ..
  have hh : |g.slope x-Gauge.central (f h i) g.step| ≤ g.floor := by
    rw [slope,Gauge.central,←sub_div,abs_div,abs_of_pos (mul_pos (by norm_num) g.hp),
      div_le_iff₀ (mul_pos (by norm_num) g.hp),abs_le]
    have h₃ : |x 3 - f h i g.step| ≤ g.threshold := hx 3
    have h₄ : |x 4 - f h i (-g.step)| ≤ g.threshold := hx 4
    constructor <;>linarith [(abs_le.mp h₃).1,(abs_le.mp h₃).2,(abs_le.mp h₄).1,(abs_le.mp h₄).2]
  have hw : |g.slope x-deriv (f h i) 0| < 2*g.floor := by
    rw [two_mul]
    exact lt_of_le_of_lt (abs_sub_le _ _ _) (add_lt_add_of_le_of_lt hh (g.bound i).2)
  have h₀ : -g.threshold ≤ x 0-f h i 0 := (he 0).1
  have h₁ : x 1-cut h i ≤ g.threshold := (he 1).2
  have h₂ : x 2-(1-f h i 0) ≤ g.threshold := (he 2).2
  exact ⟨⟨by linarith [(range h i).1.1,(range h i).2.1.2],by linarith [(range h i).1.1],
    by linarith [(g.bound i).1,(abs_lt.mp hw).1]⟩,hw⟩

end Fixture
end Initial
end Tape
end RenewableSelfRevision.Recovery
