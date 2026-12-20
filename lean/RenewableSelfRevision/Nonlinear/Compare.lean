import RenewableSelfRevision.Nonlinear.Grid

/-! Initial-state comparison by passage from the explicit clipped grid
recursion. The bounds are independent of time for a common driver. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real Filter Topology
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} {n j : ℕ}
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {x y : κ → ℝ} (w : Path κ T)

def initialPath (s : Time T) : Path κ s.val :=
  piece (⟨0,le_rfl,s.property.1.trans s.property.2⟩ : Time T)
    (by simpa using s.property.2) w

theorem flow_prefix (hb : LipschitzWith K b) (hx : 0 ≤ x) (s : Time T) :
    flow b x (initialPath w s) (lastTime s.property.1) = flow b x w s := by
  let a : Time T := ⟨0,le_rfl,s.property.1.trans s.property.2⟩
  have ha : a.val+s.val ≤ T := by simpa [a] using s.property.2
  have he := flow_piece a ha x w hb
  rw [show flow b x w a = x from flow_start x w hb (s.property.1.trans s.property.2) hx] at he
  rw [initialPath,← he,piece_apply]
  exact congrArg (flow b x w) (Subtype.ext (zero_add _))

theorem approx_order (hT : 0 ≤ T) (hb : LipschitzWith K b) (ho : Cooperative b)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hk : T/n*K ≤ 1) (hj : j ≤ n) :
    approx hT n b x w j ≤ approx hT n b y w j := by
  induction j with
  | zero => exact hxy
  | succ j ih =>
    have hn := Nat.zero_lt_of_lt (show j < n from hj)
    exact step_order hb ho (by positivity) hk _ ((approx_euler hT w hn b hx).nonneg (by omega))
      (ih (by omega))

theorem approx_dist (hT : 0 ≤ T) (hb : LipschitzWith K b) (ho : Cooperative b)
    (hs : Shift b) (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : T/n*K ≤ 1) (hj : j ≤ n) :
    dist (approx hT n b x w j) (approx hT n b y w j) ≤ dist x y := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have hn := Nat.zero_lt_of_lt (show j < n from hj)
    rw [approx,approx]
    exact (step_dist hb ho hs (by positivity) hk _
      ((approx_euler hT w hn b hx).nonneg (by omega))
      ((approx_euler hT w hn b hy).nonneg (by omega))).trans (ih (by omega))

theorem small_step (T : ℝ) (K : ℝ≥0) : ∀ᶠ n : ℕ in atTop, T/n*K ≤ 1 := by
  have he := (grid_limit T).mul_const (K:ℝ)
  rw [zero_mul] at he
  exact he.eventually_le_const one_pos

theorem ordered (hb : LipschitzWith K b) (ho : Cooperative b) : Ordered b := by
  intro T x y w hx hxy s
  rw [← flow_prefix w hb hx s,← flow_prefix w hb (hx.trans hxy) s]
  apply le_of_tendsto_of_tendsto (approx_final _ _ hb hx) (approx_final _ _ hb (hx.trans hxy))
  exact (small_step s.val K).mono fun _ h => approx_order _ _ hb ho hx hxy h le_rfl

theorem nonexpansive (hb : LipschitzWith K b) (ho : Cooperative b) (hs : Shift b) :
    Nonexpansive b := by
  intro T x y w hx hy
  refine (ContinuousMap.dist_le dist_nonneg).mpr fun s => ?_
  rw [← flow_prefix w hb hx s,← flow_prefix w hb hy s]
  apply le_of_tendsto ((approx_final _ _ hb hx).dist (approx_final _ _ hb hy))
  exact (small_step s.val K).mono fun _ h => approx_dist _ _ hb ho hs hx hy h le_rfl

end RenewableSelfRevision.Nonlinear
