import RenewableSelfRevision.Nonlinear.Pressure

/-! A coordinate with full driving support can leave any bounded region
in unit time. The drift is bounded on surviving trajectories. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter Topology Metric
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) {T A M : ℝ}

theorem integ_bound (hb : Continuous b) {y : Path κ T} (hu : ∀ s, ‖b (y s)‖ ≤ M)
    (t : Time T) : ‖integ b y t‖ ≤ M*t.val := by
  rw [integ_apply _ _ hb]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=M) ?_).trans
    (by rw [sub_zero,abs_of_nonneg t.property.1])
  intro s hs
  rw [uIoc_of_le t.property.1] at hs
  rw [extend_mem _ _ ⟨hs.1.le,hs.2.trans t.property.2⟩]
  exact hu _

theorem live_upper (hb : LipschitzWith K b) (j : κ)
    (hu : ∀ x ∈ G, x j ≤ A) (hf : ∀ x ∈ G, ‖b x‖ ≤ M)
    {w : Path κ 1} (hw : w ∈ live b G 1 0) :
    center w (lastTime zero_le_one) j ≤ A+M := by
  let t := lastTime zero_le_one
  let y := flow b 0 w
  have he := ((reflect_le 0 (center w+integ b y) t j A).mp
    ((congrArg (fun z : Path κ 1 => z t j) (flow_eq 0 w hb)).symm.trans_le (hu _ (hw t)))).1
  have ht := integ_bound hb.continuous (y:=y) (fun s => hf _ (hw s)) t
  have hl := (norm_le_pi_norm _ j).trans ht
  change |integ b y t j| ≤ M*1 at hl
  change 0+(center w t j + integ b y t j) ≤ A at he
  change center w t j ≤ _
  linarith [(abs_le.mp hl).1]

theorem prob_strict (hs : Function.Surjective D) (hb : LipschitzWith K b)
    (hg : Domain G) (j : κ) : prob D b G 1 < 1 := by
  obtain ⟨M,hM⟩ := hg.compact.bddAbove_image hb.continuous.norm.continuousOn
  obtain ⟨A,hA⟩ := hg.compact.bddAbove_image (continuous_apply j).continuousOn
  let m : κ → ℝ := fun _ => A+M+3
  obtain ⟨v,hv⟩ := hs m
  have hp := ball_pos D v one_pos
  rw [hv] at hp
  have hu : live b G 1 0 ⊆ (ball (segment m) 1)ᶜ := by
    intro w hw he
    have hh := live_upper hb j (A:=A) (M:=M) (fun x hx => hA ⟨x,hx,rfl⟩)
      (fun x hx => hM ⟨x,hx,rfl⟩) hw
    let t := lastTime zero_le_one
    have h := coord ((ContinuousMap.dist_apply_le_dist t).trans
      (center_dist w (segment m))) j
    have hu : center (segment m) t j = A+M+3 := by
      rw [Wiener.segment,window_diff]
      simp [Wiener.line,t,lastTime,m]
    rw [hu] at h
    change dist w (segment m) < 1 at he
    change center w t j ≤ A+M at hh
    linarith [(abs_le.mp h).1]
  refine (measureReal_mono (μ:=window D 1) hu).trans_lt ?_
  rw [measureReal_compl isOpen_ball.measurableSet]
  simpa using sub_lt_self (1:ℝ) hp

theorem loss_pos [DecidableEq ι] (hs : Function.Surjective D)
    (hb : LipschitzWith K b) (ho : Ordered b) (hg : Domain G) (j : κ) :
    0 < loss D b G :=
  (div_pos (neg_pos.mpr (log_neg (prob_pos D hs hb hg zero_le_one)
    (prob_strict D hs hb hg j))) one_pos).trans_le ((loss_spec D hs hb ho hg).1 1 one_pos)

end RenewableSelfRevision.Nonlinear
