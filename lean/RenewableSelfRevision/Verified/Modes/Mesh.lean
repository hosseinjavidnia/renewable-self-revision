import RenewableSelfRevision.Verified.Modes.Quadrature
/-! Equally spaced nonnegative time grids and scalar Wiener increments. -/
noncomputable section
namespace RenewableSelfRevision.Modes
open HistoricalFieldClosure HistoricalFieldAudit MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal NNReal
set_option maxHeartbeats 600000

open Finset
def grid (s t : ℝ≥0) (n k : ℕ) := s + (k : ℝ≥0) * (t-s) / n
def ticks (s t : ℝ≥0) (n k : ℕ) : ℝ := grid s t n k

theorem grid_mono (s t : ℝ≥0) (n : ℕ) : Monotone (grid s t n) := by
  intro i j h
  unfold grid
  gcongr

theorem ticks_mono (s t : ℝ≥0) (n : ℕ) : Monotone (ticks s t n) :=
  fun _ _ h => NNReal.coe_le_coe.mpr (grid_mono s t n h)

theorem ticks_expr {s t : ℝ≥0} (h : s ≤ t) (n k : ℕ) :
    ticks s t n k = (s:ℝ) + (k:ℝ) * ((t:ℝ)-s) / n := by
  simp [ticks,grid,NNReal.coe_sub h]
theorem ticks_zero (s t : ℝ≥0) (n : ℕ) : ticks s t n 0 = s := by simp [ticks,grid]
theorem ticks_end {s t : ℝ≥0} (h : s ≤ t) (n : ℕ) (hn : 1 ≤ n) : ticks s t n n = t := by
  rw [ticks_expr h]
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  field_simp
  ring
theorem ticks_fine {s t : ℝ≥0} (h : s ≤ t) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ k < n, ticks s t n (k+1) - ticks s t n k < δ := by
  have p : Tendsto (fun n : ℕ => ((t:ℝ)-s)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [p.eventually (gt_mem_nhds hd)] with n hn k _
  rw [ticks_expr h,ticks_expr h,Nat.cast_add,Nat.cast_one]
  convert hn using 1
  ring

theorem uniform_limit {f g w : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (g x) x)
    (hg : Continuous g) (hw : Continuous w)
    {s t : ℝ≥0} (h : s ≤ t) :
    Tendsto (fun n => left f w (ticks s t n) n) atTop (𝓝 (parts f g w s t)) :=
  limit_left hd hg hw _ (ticks_mono s t) (ticks_zero s t) (ticks_end h) (ticks_fine h)

def test (f : ℝ → ℝ) (s t : ℝ≥0) (n k : ℕ) : ℝ →L[ℝ] ℝ :=
  f (ticks s t n k) • ContinuousLinearMap.id ℝ ℝ

theorem sum_form (f : ℝ → ℝ) (w : Path) (s t : ℝ≥0) (n : ℕ) :
    Wiener.testSum (grid s t n) n (test f s t n) w =
      left f (fun u => w u.toNNReal) (ticks s t n) n := by
  simp [Wiener.testSum,test,left,ticks]

theorem var_form (f : ℝ → ℝ) (s t : ℝ≥0) (n : ℕ) :
    (Wiener.testVar scalar (grid s t n) n (test f s t n) : ℝ) =
      left (fun u => f u ^ 2) id (ticks s t n) n := by
  rw [Wiener.testVar,NNReal.coe_sum,left]
  apply sum_congr rfl
  intro k _
  rw [NNReal.coe_mul,Wiener.energy_real,Wiener.dt,NNReal.coe_sub (grid_mono s t n (Nat.le_succ k))]
  simp [test,scalar,ticks,mul_comm]

end RenewableSelfRevision.Modes

