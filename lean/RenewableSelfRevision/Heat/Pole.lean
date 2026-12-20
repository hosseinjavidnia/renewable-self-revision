import RenewableSelfRevision.Heat.Width
import Mathlib.Analysis.Calculus.LHopital

/-! Quadratic opening at the reflecting end and the resulting pole in
the quiet loss as reliability approaches its ceiling. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Real Filter Topology Set
variable {v t : ℝ}

theorem opening (hv : 0 < v) (ht : 0 < t) :
    Tendsto (fun x => (u v t 0-u v t x)/x^2) (𝓝[>] 0) (𝓝 (-dt v t 0/v)) := by
  let f (x : ℝ) := u v t 0-u v t x
  let g (x : ℝ) := x^2
  have hf (x : ℝ) : HasDerivAt f (-dx v t x) x := (u_space_deriv hv ht x).const_sub _
  have hg (x : ℝ) : HasDerivAt g (2*x) x := by
    simpa [g] using (hasDerivAt_pow 2 x)
  have he := ((hasDerivAt_iff_tendsto_slope_zero.mp (dx_deriv hv ht 0)).mono_left
    (nhdsGT_le_nhdsNE 0)).const_mul (-(1:ℝ)/2)
  rw [show -(1:ℝ)/2 * (2/v*dt v t 0) = -dt v t 0/v by ring] at he
  refine HasDerivAt.lhopital_zero_nhdsGT
    (f:=f) (g:=g) (f':=fun x => -dx v t x) (g':=fun x => 2*x)
    (Eventually.of_forall hf) (Eventually.of_forall hg) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (mul_pos two_pos (show 0 < x from hx)).ne'
  · have h := (hf 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa [f] using h
  · have h := (hg 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa [g] using h
  · exact he.congr fun x => by rw [smul_eq_mul,zero_add,dx_zero,sub_zero]; ring

theorem width_opening (hv : 0 < v) (ht : 0 < t) :
    Tendsto (fun θ => (u v t 0-θ)/(width v t θ)^2) (𝓝[<] (u v t 0))
      (𝓝 (-dt v t 0/v)) := by
  refine Tendsto.congr' ?_ ((opening hv ht).comp (width_limit hv ht))
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (u_pos hv ht))] with θ h h'
  simp only [Function.comp_apply,(width_spec hv ht h' h).2]

theorem pole (hv : 0 < v) (ht : 0 < t) (q : ℝ) (p : ℝ → ℝ)
    (hp : ∀ θ : ℝ, 0 < θ → θ < u v t 0 → p θ = π^2*q/(8*(width v t θ)^2)) :
    Tendsto (fun θ => (u v t 0-θ)*p θ) (𝓝[<] (u v t 0))
      (𝓝 (π^2*q/(8*v) * (-deriv (fun s => u v s 0) t))) := by
  have he := (width_opening hv ht).const_mul (π^2*q/8)
  rw [(u_time_deriv hv ht 0).deriv,show π^2*q/(8*v)*(-dt v t 0) =
    π^2*q/8*(-dt v t 0/v) by ring]
  refine Tendsto.congr' ?_ he
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (lt_mem_nhds (u_pos hv ht))] with θ h h'
  rw [hp θ h' h]
  ring

theorem pole_pos (hv : 0 < v) (ht : 0 < t) {q : ℝ} (hq : 0 < q) :
    0 < π^2*q/(8*v) * (-deriv (fun s => u v s 0) t) :=
  mul_pos (by positivity) (neg_pos.mpr (u_time_neg hv ht))

end RenewableSelfRevision.Heat
