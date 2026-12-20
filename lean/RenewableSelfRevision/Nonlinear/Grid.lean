import RenewableSelfRevision.Nonlinear.Order

/-! Uniform time grids including both endpoints. The same approximants
are used for order comparison and finite-dimensional Gaussian estimates. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real Filter Topology
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} (hT : 0 ≤ T) {n j : ℕ}
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {x y : κ → ℝ} (w : Path κ T)

def grid (hT : 0 ≤ T) (n i : ℕ) :=
  projIcc 0 T hT ((i:ℝ)*(T/n))

theorem grid_eq (hn : 0 < n) (hj : j ≤ n) : (grid hT n j).val = (j:ℝ)*(T/n) := by
  have he : (n:ℝ)*(T/n) = T := by field_simp
  have h : (j:ℝ)*(T/n) ∈ Icc 0 T := ⟨by positivity,by
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity)).trans_eq he⟩
  rw [grid,projIcc_of_mem _ h]

theorem grid_zero (hn : 0 < n) : (grid hT n 0).val = 0 := by
  rw [grid_eq hT hn (Nat.zero_le _)]
  simp

theorem grid_last (hn : 0 < n) : (grid hT n n).val = T := by
  rw [grid_eq hT hn le_rfl]
  field_simp

theorem grid_step (hj : j < n) : stepSize (grid hT n) j = T/n := by
  have hn := Nat.zero_lt_of_lt hj
  rw [stepSize,grid_eq hT hn hj,grid_eq hT hn hj.le,Nat.cast_succ]
  ring

theorem grid_mesh (n : ℕ) : Mesh n (grid hT n) id (T/n) := fun _ hj =>
  (grid_step hT hj).le

theorem grid_limit (T : ℝ) : Tendsto (fun n : ℕ => T/n) atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.const_div_atTop T

def approx (hT : 0 ≤ T) (n : ℕ) (b : (κ → ℝ) → (κ → ℝ)) (x : κ → ℝ)
    (w : Path κ T) : ℕ → κ → ℝ
  | 0 => x
  | i+1 => step b (T/n) (w (grid hT n (i+1)) - w (grid hT n i)) (approx hT n b x w i)

omit [Fintype κ] in
theorem approx_euler (hn : 0 < n) (b : (κ → ℝ) → (κ → ℝ)) (hx : 0 ≤ x) :
    Euler n b (grid hT n) id (fun i => center w (grid hT n i)) (approx hT n b x w) := by
  refine ⟨grid_zero hT hn,?_,fun _ _ => le_rfl,?_,hx,?_⟩
  · intro j hj
    have hg : 0 ≤ stepSize (grid hT n) j := (show 0 ≤ T/n by positivity).trans_eq (grid_step hT hj).symm
    exact (show (grid hT n j).val ≤ (grid hT n (j+1)).val from
      sub_nonneg.mp hg)
  · rw [center_apply,← extend_time w (grid hT n 0),grid_zero hT hn,sub_self]
  · intro j hj
    rw [approx,step,center_apply,center_apply,sub_sub_sub_cancel_right,grid_step hT hj]
    rfl

theorem approx_limit (hb : LipschitzWith K b) (hx : 0 ≤ x) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Matched (flow b x w) n (grid hT n) (approx hT n b x w) ε := by
  have hn := eventually_gt_atTop (0:ℕ)
  refine euler_limit x w hb (q:=fun _ => id)
    (z:=fun n i => center w (grid hT n i)) (d:=fun n => T/n)
    (hn.mono fun _ h => approx_euler hT w h b hx)
    (Eventually.of_forall (grid_mesh hT)) ?_ ?_ ?_ (grid_limit T) he
  · exact Tendsto.congr' (hn.mono fun _ h => (grid_last hT h).symm) tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact Eventually.of_forall fun _ _ _ => by rw [dist_self]; positivity

theorem approx_final (hb : LipschitzWith K b) (hx : 0 ≤ x) :
    Tendsto (fun n => approx hT n b x w n) atTop (𝓝 (flow b x w (lastTime hT))) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  exact (approx_limit hT w hb hx he).mono fun _ h => h.2.2 _ rfl

end RenewableSelfRevision.Nonlinear
