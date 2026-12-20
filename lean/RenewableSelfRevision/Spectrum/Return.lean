import RenewableSelfRevision.Spectrum.Lower

/-! The normalized survival amplitude is itself an admissible trial in
the limit. Its energy bill is bounded by the loss at the given horizon. -/
noncomputable section
namespace RenewableSelfRevision.Spectrum
open Set Filter Topology MeasureTheory Energy TraceWalk TraceOperator Markov.Law
open scoped RealInnerProductSpace Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  (D : (κ → ℝ) →L[ℝ] (ι → ℝ)) {v : ι → ℝ} (m : ι → ℝ)
  {G : Set (ι → ℝ)} {γ t B : ℝ} (hv : ∀ i, 0 < v i)
  (hD : Diagonal v D) (hg : Joint.Geometry G γ)

def unitize (f : Energy.Space ι) := ‖f‖⁻¹ • f

theorem unitize_props {f : Energy.Space ι} (hp : 0 < ‖f‖) (hg : supported G f) (hn : 0 ≤ f) :
    ‖unitize f‖ = 1 ∧ supported G (unitize f) ∧ 0 ≤ unitize f := by
  refine ⟨?_,?_,?_⟩
  · rw [unitize,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · filter_upwards [hg,Lp.coeFn_smul ‖f‖⁻¹ f] with x hx he h
    rw [unitize,he,Pi.smul_apply,hx h,smul_zero]
  · rw [← Lp.coeFn_nonneg] at hn ⊢
    filter_upwards [hn,Lp.coeFn_smul ‖f‖⁻¹ f] with x hx he
    rw [unitize,he,Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hp.le) hx

theorem quotient_unit (A : Energy.Space ι →L[ℝ] Energy.Space ι) {x : Energy.Space ι}
    (hx : 0 < ‖x‖) : quotient A (unitize x) = quotient A x := by
  rw [quotient,unitize,map_smul,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_cancel₀ hx.ne',one_pow,
    div_one,quotient]
  ring

include hv hg

theorem mesh_energy (hB : 0 < B) (hn : 0 < horizon (t*clock v) B)
    (hp : 0 < ‖mesh v m hg.compact t B‖) :
    discrete v m B⁻¹ (unitize (mesh v m hg.compact t B)) ≤
    -Real.log (‖mesh v m hg.compact t B‖/‖ground v m hg.compact‖) * clock v /
      ((horizon (t*clock v) B:ℝ)/B^2) := by
  have hc := TraceWalk.clock_pos v hv
  obtain ⟨hs,hnn⟩ := mesh_nn m hv hg (t:=t) hB
  obtain ⟨h1,h2,_⟩ := unitize_props hp hs hnn
  rw [ray m hv hg hB h2 h1,quotient_unit _ hp]
  have h0 := norm_ground m hg.pos (box hg) v hg.compact
  have he := orbit_bound _ (symmetric_step v m hg.compact.measurableSet B)
    (positive_step v m hg.compact.measurableSet B hv) hn (x:=ground v m hg.compact) hp
  change (‖mesh v m hg.compact t B‖/‖ground v m hg.compact‖)^(1/(horizon (t*clock v) B:ℝ)) ≤
    quotient (step v m hg.compact.measurableSet B) (mesh v m hg.compact t B) at he
  rw [Real.rpow_def_of_pos (div_pos hp h0)] at he
  have hl := (Real.add_one_le_exp _).trans he
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_left hl 1)
    (mul_nonneg hc.le (sq_nonneg B))).trans
  rw [div_div_eq_mul_div]
  apply le_of_eq
  ring

theorem shape_trial (ht : 0 < t) {f : Energy.Space ι} (hp : 0 < ‖f‖)
    (hl : Tendsto (fun n : ℕ => mesh v m hg.compact t n) atTop (𝓝 f)) :
    ∃ u : Trial G, u.amp = unitize f ∧ bill v m u ≤
      -Real.log (‖f‖/‖ground v m hg.compact‖)/t := by
  have hc := TraceWalk.clock_pos v hv
  have h0 := norm_ground m hg.pos (box hg) v hg.compact
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hn := (Upper.horizon_tendsto (mul_pos ht hc)).comp hN
  have hu := (hl.norm.inv₀ hp.ne').smul hl
  have hd := ((hl.norm.div_const ‖ground v m hg.compact‖).log (div_pos hp h0).ne').neg
  have hb := (hd.mul_const (clock v)).div hn (mul_pos ht hc).ne'
  rw [mul_div_mul_right _ _ hc.ne'] at hb
  have hr := hN.eventually (eventually_gt_atTop (0:ℝ))
  have hs := hl.norm.eventually_const_lt hp
  refine mesh_pass m hg.compact.measurableSet hv (tendsto_inv_atTop_nhdsGT_zero.comp hN)
    hb hu ?_ ?_
  · filter_upwards [hr,hs] with n hh hh'
    exact unitize_props hh' (mesh_nn m hv hg hh).1 (mesh_nn m hv hg hh).2
  filter_upwards [hr,hs,hn.eventually_const_lt (mul_pos ht hc)] with n hh hh' ha
  have hz : 0 < (horizon (t*clock v) n:ℝ) :=
    (div_pos_iff_of_pos_right (pow_pos hh 2)).mp ha
  exact mesh_energy m hv hg hh (Nat.cast_pos.mp hz) hh'

end RenewableSelfRevision.Spectrum
