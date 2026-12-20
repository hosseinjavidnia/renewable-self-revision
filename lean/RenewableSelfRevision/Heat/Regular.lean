import RenewableSelfRevision.Heat.Derivative

/-! Classical heat equation at positive times, including the spatial
derivatives at the two boundary points. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Real Filter Topology Set
variable {v τ x : ℝ}

theorem space_summable (hv : 0 < v) (ht : 0 < τ) (x : ℝ) :
    Summable (spaceTerm v τ x) :=
  Summable.of_norm_bounded (tail_sum (by positivity : 0 < v*τ/4))
    (space_bound hv ht le_rfl x)

theorem time_summable (hv : 0 < v) (ht : 0 < τ) (x : ℝ) :
    Summable (timeTerm v τ x) :=
  Summable.of_norm_bounded ((tail_sum (by positivity : 0 < v*τ/4)).mul_left (1/τ))
    (time_bound hv ht le_rfl x)

theorem u_time_deriv (hv : 0 < v) (ht : 0 < τ) (x : ℝ) :
    HasDerivAt (fun t => u v t x) (dt v τ x) τ := by
  let δ := τ/2
  have hd : 0 < δ := half_pos ht
  have hm : τ ∈ Ioi δ := half_lt_self ht
  exact hasDerivAt_tsum_of_isPreconnected
    (g:=fun j t => term v t x j) (g':=fun j t => timeTerm v t x j)
    ((tail_sum (by positivity : 0 < v*δ/4)).mul_left (1/δ)) isOpen_Ioi isPreconnected_Ioi
    (fun j t _ => derive_time v t x j)
    (fun j _ h => time_bound hv hd (le_of_lt h) x j) hm (term_summable hv ht x) hm

theorem u_space_deriv (hv : 0 < v) (ht : 0 < τ) (x : ℝ) :
    HasDerivAt (u v τ) (dx v τ x) x :=
  hasDerivAt_tsum (g:=fun j y => term v τ y j) (g':=fun j y => spaceTerm v τ y j)
    (tail_sum (by positivity : 0 < v*τ/4)) (fun j y => derive_space v τ y j)
    (fun j y => space_bound hv ht le_rfl y j) (term_summable hv ht x) x

theorem dx_deriv (hv : 0 < v) (ht : 0 < τ) (x : ℝ) :
    HasDerivAt (dx v τ) (2/v * dt v τ x) x := by
  rw [dt,← tsum_mul_left]
  refine hasDerivAt_tsum (g:=fun j y => spaceTerm v τ y j) (g':=fun j y => 2/v * timeTerm v τ y j)
    (((tail_sum (by positivity : 0 < v*τ/4)).mul_left (1/τ)).mul_left (2/v))
    (fun j y => derive_second hv τ y j) ?_ (space_summable hv ht x) x
  intro j y
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 2/v)]
  exact mul_le_mul_of_nonneg_left (time_bound hv ht le_rfl y j) (by positivity)

theorem heat_equation (hv : 0 < v) (ht : 0 < τ) (x : ℝ) :
    deriv (fun t => u v t x) τ = v/2 * deriv (deriv (u v τ)) x := by
  have he : deriv (u v τ) = dx v τ := funext fun _ => (u_space_deriv hv ht _).deriv
  rw [he,(dx_deriv hv ht x).deriv,(u_time_deriv hv ht x).deriv]
  field_simp

theorem dx_zero (v τ : ℝ) : dx v τ 0 = 0 := by simp [dx,spaceTerm]

theorem u_neumann (hv : 0 < v) (ht : 0 < τ) : deriv (u v τ) 0 = 0 := by
  rw [(u_space_deriv hv ht 0).deriv,dx_zero]

theorem dt_continuous (hv : 0 < v) (ht : 0 < τ) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => dt v p.1 p.2) (τ,x) := by
  let δ := τ/2
  have hd : 0 < δ := half_pos ht
  apply tendsto_tsum_of_dominated_convergence
    (f:=fun (p : ℝ × ℝ) j => timeTerm v p.1 p.2 j)
    (g:=timeTerm v τ x) ((tail_sum (by positivity : 0 < v*δ/4)).mul_left (1/δ))
  · intro j
    exact (show Continuous (fun p : ℝ × ℝ => timeTerm v p.1 p.2 j)
      by unfold timeTerm; fun_prop).tendsto (τ,x)
  · filter_upwards [(continuous_fst.tendsto (τ,x)).eventually_const_lt (half_lt_self ht)]
      with p hp j
    exact time_bound hv hd hp.le p.2 j

end RenewableSelfRevision.Heat
