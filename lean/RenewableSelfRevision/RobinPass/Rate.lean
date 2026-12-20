import RenewableSelfRevision.RobinPass.Limit

/-! Transfer uniform discrete estimates to the limiting log pressure.
The constants can depend on the requested strict comparison rate. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Markov Markov.Law Service Upper Filter Topology
variable {b c u r : ℝ}

def Above (b u : ℝ) :=
  ∀ r : ℝ, u < r → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ n : ℕ,
    mass b N n ≤ c * Real.exp ((n:ℝ)*(r/N^2))

def Below (b u : ℝ) :=
  ∀ r : ℝ, r < u → ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, ∀ n : ℕ,
    c * Real.exp ((n:ℝ)*(r/N^2)) ≤ mass b N n

theorem scalar_limit (b : ℝ) :
    Tendsto (fun T => Real.log (fullMass X (box Unit) L (price b) T)/T) atTop
      (𝓝 (fullPressure X (box Unit) L (price b))) := by
  have hg := box_geometry (κ:=Unit)
  exact full_limit X _ L _ hg.down hg.nn hg.compact.isClosed hg.pos hg.box

theorem scalar_pos (b : ℝ) {T : ℝ} (ht : 0 ≤ T) :
    0 < fullMass X (box Unit) L (price b) T := by
  have hg := box_geometry (κ:=Unit)
  exact full_pos X _ L _ hg.down hg.nn hg.compact.isClosed hg.pos hg.box ht

theorem constant_limit (hc : 0 < c) (r : ℝ) :
    Tendsto (fun T => Real.log (c * Real.exp (T*r))/T) atTop (𝓝 r) := by
  have he := (tendsto_id.const_div_atTop (Real.log c)).add_const r
  rw [zero_add] at he
  refine Tendsto.congr' ?_ he
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp,id_eq]
  field_simp

theorem pressure_le (hu : Above b u) :
    fullPressure X (box Unit) L (price b) ≤ u := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  obtain ⟨c,hc,h⟩ := hu r hr
  apply le_of_tendsto_of_tendsto (scalar_limit b) (constant_limit hc r)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  refine div_le_div_of_nonneg_right (Real.log_le_log (scalar_pos b ht.le) ?_) ht.le
  exact le_of_tendsto_of_tendsto (mass_limit ht.le b) (exponent_limit ht c r)
    (h.mono fun N hN => hN (horizon T N))

theorem pressure_ge (hl : Below b u) :
    u ≤ fullPressure X (box Unit) L (price b) := by
  apply le_of_forall_lt_imp_le_of_dense
  intro r hr
  obtain ⟨c,hc,h⟩ := hl r hr
  apply le_of_tendsto_of_tendsto (constant_limit hc r) (scalar_limit b)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) ht.le
  exact le_of_tendsto_of_tendsto (exponent_limit ht c r) (mass_limit ht.le b)
    (h.mono fun N hN => hN (horizon T N))

theorem pressure_eq (hu : Above b u) (hl : Below b u) :
    fullPressure X (box Unit) L (price b) = u :=
  le_antisymm (pressure_le hu) (pressure_ge hl)

end RenewableSelfRevision.RobinPass
