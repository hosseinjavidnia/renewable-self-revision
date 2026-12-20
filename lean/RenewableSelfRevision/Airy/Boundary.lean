import RenewableSelfRevision.Airy.Generator

/-! Reflection and killing at the two ends of the interval. A lower
test is clipped at zero where it becomes negative. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Filter Set Topology Real

def reward (a : ℝ) (f : ℝ → ℝ) (y : ℝ) := if max 0 y ≤ a then f (max 0 y) else 0
def positive (f : ℝ → ℝ) (x : ℝ) := max 0 (f x)

structure Super (F : Test) (d : ℝ → ℝ) (a r : ℝ) : Prop where
  pos : ∀ x ∈ Icc 0 a, 0 < F.f x
  reflect : F.p 0 < 0
  strict : ∀ x ∈ Icc 0 a, F.G d r x < 0

structure Sub (F : Test) (d : ℝ → ℝ) (a r : ℝ) : Prop where
  left : F.f 0 < 0
  right : F.f a < 0
  some : ∃ x ∈ Icc 0 a, 0 < F.f x
  strict : ∀ x ∈ Icc 0 a, 0 ≤ F.f x → 0 < F.G d r x

variable {F : Test} {a r : ℝ} {d : ℝ → ℝ}

theorem near_raw {P : ℝ → Prop} (hd : Continuous d)
    (hu : ∀ x ∈ Icc 0 a, ∀ᶠ y in 𝓝 x, P y) (σ : ℝ) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ Icc 0 a, P (raw d h x σ) := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
  intro x hx
  have hc : Continuous (fun p : ℝ × ℝ => raw d p.1 p.2 σ) := by unfold raw; fun_prop
  exact (hc.tendsto ((0:ℝ),x)).eventually (by simpa [raw] using hu x hx)

theorem reward_nn (a : ℝ) (f : ℝ → ℝ) (y : ℝ) : 0 ≤ reward a (positive f) y := by
  unfold reward positive
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem reflect_le (hh : F.p 0 < 0) : ∀ᶠ y in 𝓝 0, F.f (max 0 y) ≤ F.f y := by
  have he : ∀ᶠ y in 𝓝 (0:ℝ), F.p y < 0 :=
    F.slope_cont.continuousAt.eventually_lt continuousAt_const hh
  obtain ⟨s,hs,hs',hs''⟩ := mem_nhds_iff.mp he
  obtain ⟨ε,hε,hu⟩ := Metric.isOpen_iff.mp hs' 0 hs''
  have ha : AntitoneOn F.f (Metric.ball 0 ε) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_ball _ _) F.continuous.continuousOn
      (fun x _ => (F.first x).hasDerivWithinAt) ?_
    intro x hx
    exact le_of_lt (hs (hu (interior_subset hx)))
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with y hy
  rcases le_total 0 y with h|h
  · rw [max_eq_right h]
  rw [max_eq_left h]
  exact ha hy (Metric.mem_ball_self hε) h

theorem Super.near (h : Super F d a r) (x : ℝ) (hx : x ∈ Icc 0 a) :
    ∀ᶠ y in 𝓝 x, reward a F.f y ≤ F.f y := by
  have hv : ∀ᶠ y in 𝓝 x, F.f (max 0 y) ≤ F.f y := by
    rcases hx.1.eq_or_lt with he|he
    · rw [← he]
      exact reflect_le h.reflect
    filter_upwards [eventually_gt_nhds he] with y hy
    rw [max_eq_right hy.le]
  filter_upwards [hv,continuousAt_const.eventually_lt F.continuous.continuousAt (h.pos x hx)]
    with y hy hy'
  rw [reward]
  split
  · exact hy
  · exact hy'.le

theorem Sub.near (h : Sub F d a r) (x : ℝ) (hx : x ∈ Icc 0 a) :
    ∀ᶠ y in 𝓝 x, F.f y ≤ reward a (positive F.f) y := by
  by_cases hn : F.f x < 0
  · filter_upwards [F.continuous.continuousAt.eventually_lt continuousAt_const hn] with y hy
    exact hy.le.trans (reward_nn ..)
  have he : 0 < x := lt_of_le_of_ne hx.1 fun e => hn (e ▸ h.left)
  have he' : x < a := lt_of_le_of_ne hx.2 fun e => hn (e.symm ▸ h.right)
  filter_upwards [eventually_gt_nhds he,eventually_lt_nhds he'] with y hy hy'
  rw [reward,max_eq_right hy.le,if_pos hy'.le,positive]
  exact le_max_right _ _

theorem Super.step (h : Super F d a r) (hd : Continuous d) :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ x ∈ Icc 0 a, mean d (reward a F.f) u x ≤ exp (r*u^2)*F.f x := by
  filter_upwards [F.generator_upper hd isCompact_Icc h.strict,
    near_raw hd h.near 1,near_raw hd h.near (-1)] with u he h1 h2 x hx
  exact le_trans (div_le_div_of_nonneg_right (add_le_add (h1 x hx) (h2 x hx)) zero_le_two)
    (he x hx)

theorem Sub.step (h : Sub F d a r) (hd : Continuous d) :
    ∀ᶠ u : ℝ in 𝓝 0, ∀ x ∈ Icc 0 a,
      exp (r*u^2)*positive F.f x ≤ mean d (reward a (positive F.f)) u x := by
  have hk : IsCompact (Icc 0 a ∩ {x | 0 ≤ F.f x}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const F.continuous)
  filter_upwards [F.generator_lower hd hk (r:=r) (fun x hx => h.strict x hx.1 hx.2),
    near_raw hd h.near 1,near_raw hd h.near (-1)] with u he h1 h2 x hx
  rcases le_total 0 (F.f x) with hw|hw
  · rw [positive,max_eq_right hw]
    exact le_trans (he x ⟨hx,hw⟩)
      (div_le_div_of_nonneg_right (add_le_add (h1 x hx) (h2 x hx)) zero_le_two)
  rw [positive,max_eq_left hw,mul_zero,mean]
  exact div_nonneg (add_nonneg (reward_nn ..) (reward_nn ..)) zero_le_two

end RenewableSelfRevision.Airy
