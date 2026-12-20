import RenewableSelfRevision.Heat.Series

/-! A physical ceiling w at grid size w/N gives a walk of length
floor((Nσ/w)²τ) starting at the rounded-down site floor(Nx/w). -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Real Filter Topology Markov.Law

def clock (σ w : ℝ) (N : ℕ) := (N:ℝ)*(σ/w)
def site (x w : ℝ) (N : ℕ) := ⌊(N:ℝ)*(x/w)⌋₊

variable {σ w τ x : ℝ}

theorem clock_top (hs : 0 < σ) (hw : 0 < w) :
    Tendsto (clock σ w) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (div_pos hs hw)

theorem fraction :
    Tendsto (fun N : ℕ => (N:ℝ)/d N) atTop (𝓝 1) := by
  have he := (tendsto_const_nhds (x:=(1:ℝ))).sub (d_atTop.const_div_atTop (3/2))
  rw [sub_zero] at he
  refine he.congr fun N => ?_
  have hd := d_pos N
  field_simp
  unfold d
  ring

theorem clock_ratio (σ w : ℝ) :
    Tendsto (fun N => clock σ w N / d N) atTop (𝓝 (σ/w)) := by
  have h := fraction.mul_const (σ/w)
  rw [one_mul] at h
  exact h.congr fun N => by unfold clock; ring

theorem horizon_ratio (hs : 0 < σ) (hw : 0 < w) (ht : 0 < τ) :
    Tendsto (fun N => (horizon τ (clock σ w N):ℝ)/(d N)^2)
      atTop (𝓝 (τ * (σ/w)^2)) := by
  have he := ((Upper.horizon_tendsto ht).comp (clock_top hs hw)).mul
    ((clock_ratio σ w).pow 2)
  refine he.congr' ?_
  filter_upwards [(clock_top hs hw).eventually (eventually_gt_atTop (0:ℝ))] with N hN
  simp only [Function.comp_apply]
  have hd := d_pos N
  field_simp

theorem site_ratio (hx : 0 ≤ x) (hw : 0 < w) :
    Tendsto (fun N => (site x w N:ℝ)/d N) atTop (𝓝 (x/w)) := by
  have he := clock_ratio x w
  have hl := he.sub (d_atTop.const_div_atTop 1)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl he (fun N => ?_) (fun N => ?_)
  · rw [← sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr
      (Nat.lt_floor_add_one (clock x w N)).le) (d_pos N).le
  · exact div_le_div_of_nonneg_right (Nat.floor_le
      (show 0 ≤ clock x w N by unfold clock; positivity)) (d_pos N).le

theorem site_le (hx : x ≤ w) (hw : 0 < w) (N : ℕ) : site x w N ≤ N := by
  apply Nat.floor_le_of_le
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one hw).mpr hx)

def grid (σ τ x w : ℝ) (N : ℕ) :=
  walk N (horizon τ (clock σ w N)) (site x w N)

def target (σ τ x w : ℝ) := u 1 (τ*(σ/w)^2) (x/w)

theorem grid_limit (hs : 0 < σ) (hw : 0 < w) (ht : 0 < τ) (hx : 0 ≤ x) (hx' : x ≤ w) :
    Tendsto (grid σ τ x w) atTop (𝓝 (target σ τ x w)) :=
  finite_limit (by positivity) (horizon_ratio hs hw ht) (site_ratio hx hw)
    (Eventually.of_forall fun N => (site_le hx' hw N).trans (Nat.le_succ N))

theorem target_limit (hs : 0 < σ) (ht : 0 < τ) (x : ℝ) :
    Tendsto (target σ τ x) (𝓝 1) (𝓝 (u (σ^2) τ x)) := by
  have hu := u_limit (x:=x/1) (τ:=τ*(σ/1)^2) (by positivity)
    (show ContinuousAt (fun w : ℝ => τ*(σ/w)^2) 1 by fun_prop (disch := norm_num))
    (show ContinuousAt (fun w : ℝ => x/w) 1 by fun_prop (disch := norm_num))
  rw [u_time,mul_comm (σ^2)]
  simpa only [div_one] using hu

end RenewableSelfRevision.Heat
