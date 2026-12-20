import RenewableSelfRevision.Leak.Diffusion

/-! A single long driver tube suffices. Subtract the driver from the
Euler deficit and the remaining update, before reflection, is a convex
combination. This estimate has no horizon factor. -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Wiener Nonlinear RobinPass Set Filter Topology MeasureTheory Real
open scoped NNReal Classical

def restore (ℓ r : ℝ) := plus (drain ℓ) (X (-(ℓ*(1-r))))

variable {ℓ r ε a T : ℝ} {w : C(Time T,ℝ)} {n j : ℕ}

theorem restore_apply (ℓ r : ℝ) (x : Unit → ℝ) : restore ℓ r x () = ℓ*(r-x ()) := by
  change ℓ*(1-x ()) + -(ℓ*(1-r)) = _
  ring

theorem restore_lip (hl : 0 ≤ ℓ) (r : ℝ) : LipschitzWith ⟨ℓ,hl⟩ (restore ℓ r) :=
  plus_lipschitz (drain_lip hl) _

theorem approx_band (ht : 0 ≤ T) (hl : 0 ≤ ℓ) (hr : 0 ≤ r)
    (hw : ∀ t, |w t| ≤ ε) (hk : T/n*ℓ ≤ 1) (j : ℕ) :
    approx ht n (restore ℓ r) 0 (project X T w) j () ≤ r + ε + w (grid ht n j) := by
  induction j with
  | zero =>
    change (0:ℝ) ≤ _
    linarith [(abs_le.mp (hw (grid ht n 0))).1]
  | succ j ih =>
    rw [approx,step,Pi.sup_apply,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,restore_apply]
    let y := approx ht n (restore ℓ r) 0 (project X T w) j ()
    let s := w (grid ht n j)
    let t := w (grid ht n (j+1))
    have h1 : -ε ≤ s := (abs_le.mp (hw _)).1
    have h2 : -ε ≤ t := (abs_le.mp (hw _)).1
    change max 0 (y + (t-s) + T/n*(ℓ*(r-y))) ≤ r + ε + t
    change y ≤ r+ε+s at ih
    refine max_le (by linarith) ?_
    have h3 : 0 ≤ T/n*ℓ := by positivity
    linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hk),mul_le_mul_of_nonneg_left h1 h3]

theorem band (ht : 0 ≤ T) (hl : 0 ≤ ℓ) (hr : 0 ≤ r)
    (ha : r+2*ε ≤ a) (hw : ∀ t, |w t| ≤ ε) :
    project X T w ∈ live (restore ℓ r) (box a) T 0 := by
  intro t
  refine ⟨flow_nonneg _ _ (restore_lip hl r) t,?_⟩
  intro i
  cases i
  by_contra! h
  let v := flow (restore ℓ r) 0 (project X T w)
  change a < v t () at h
  obtain ⟨n,hn,hu⟩ := ((small_step T ⟨ℓ,hl⟩).and
    (approx_limit ht (project X T w) (restore_lip hl r) le_rfl (sub_pos.mpr h))).exists
  obtain ⟨j,_,hj⟩ := hu.2.1 t
  have he := lt_of_le_of_lt (dist_le_pi_dist _ _ ()) hj
  let y := approx ht n (restore ℓ r) 0 (project X T w) j ()
  change dist y (v t ()) < v t () - a at he
  rw [Real.dist_eq,abs_lt] at he
  have hh : y ≤ r + ε + w (grid ht n j) := approx_band ht hl hr hw hn j
  linarith [(abs_le.mp (hw (grid ht n j))).2]

def small (ε T : ℝ) := {w : C(Time T,ℝ) | ∀ t, |w t| ≤ ε}

theorem small_closed (ε T : ℝ) : IsClosed (small ε T) := by
  rw [small,setOf_forall]
  exact isClosed_iInter fun t => isClosed_le (continuous_eval_const t).abs continuous_const

theorem small_mass (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T → exp (-C*(T+1)) ≤ (window L T).real (small ε T) := by
  obtain ⟨C,hC,he⟩ := Coefficient.wiener_small_ball L hε
  refine ⟨C,hC,fun T ht => (he T ht).trans ?_⟩
  rw [window,measureReal_def,measureReal_def,Measure.map_apply (restrictPath_measurable T)
    (small_closed ε T).measurableSet]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [starts_zero L] with w hw h t
  change |w (timePoint t)| ≤ ε
  have h' := h _ t.property
  have he : t.val.toNNReal = timePoint t := by ext; simp [timePoint,t.property.1]
  simpa [he,hw] using h'

end RenewableSelfRevision.Leak
