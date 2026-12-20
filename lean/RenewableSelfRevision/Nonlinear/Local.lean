import RenewableSelfRevision.Nonlinear.Slow

/-! Localize the modulus comparison to a fixed bounded set. Only one
of the two trajectories needs to be bounded in advance. Truncation is
an intermediate argument and is removed from the conclusion. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real intervalIntegral
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} {n : ℕ} {Δ d M ε : ℝ}
  {K : ℝ≥0} {b c : (κ → ℝ) → (κ → ℝ)} {t : ℕ → Time T} {q : ℕ → ℕ}
  {z y : ℕ → κ → ℝ} {w v : Path κ T} {x : κ → ℝ}

def clip (M : ℝ) (x : κ → ℝ) (i : κ) := max (-M) (min (x i) M)

theorem clip_lipschitz (M : ℝ) : LipschitzWith 1 (clip (κ:=κ) M) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one,one_mul]
  refine (dist_pi_le_iff dist_nonneg).mpr fun i => ?_
  rw [Real.dist_eq]
  have h := coord (le_refl (dist u v)) i
  exact (abs_max_sub_max_le_max ..).trans (max_le (by simp)
    ((abs_min_sub_min_le_max ..).trans (max_le h (by simp))))

theorem clip_bound (hM : 0 ≤ M) (u : κ → ℝ) : ‖clip M u‖ ≤ M := by
  refine (pi_norm_le_iff_of_nonneg hM).mpr fun i => ?_
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left ..,max_le (by linarith) (min_le_right ..)⟩

theorem clip_eq (hx : ‖x‖ ≤ M) : clip M x = x := by
  ext i
  have hh := (norm_le_pi_norm x i).trans hx
  rw [Real.norm_eq_abs,abs_le] at hh
  rw [clip,min_eq_left hh.2,max_eq_right hh.1]

theorem local_drift (hb : LipschitzWith K b) (hx : ‖x‖ ≤ M) :
    ‖b x‖ ≤ ‖b 0‖ + K*M := by
  have he := hb.norm_sub_le 0 x
  rw [zero_sub,norm_neg] at he
  exact (norm_le_norm_add_norm_sub _ _).trans
    (add_le_add le_rfl (he.trans (mul_le_mul_of_nonneg_left hx K.coe_nonneg)))

theorem flow_change {K' : ℝ≥0} (hb : LipschitzWith K b) (hc : LipschitzWith K' c)
    (he : ∀ s, b (flow b x w s) = c (flow b x w s)) :
    flow b x w = flow c x w := by
  let v := flow b x w
  have hh : integ b v = integ c v := by
    apply ContinuousMap.ext
    intro s
    rw [integ_apply _ _ hb.continuous,integ_apply _ _ hc.continuous]
    apply integral_congr
    intro r hr
    rw [uIcc_of_le s.property.1] at hr
    dsimp only
    rw [extend_mem v _ ⟨hr.1,hr.2.trans s.property.2⟩]
    exact he _
  apply flow_unique _ _ _ hc
  change reflect x (center w + integ c v) = v
  rw [← hh]
  exact solve x w hb

omit [Fintype κ] in
theorem Euler.change (h : Euler n b t q z y)
    (he : ∀ i ≤ n, b (y i) = c (y i)) : Euler n c t q z y :=
  ⟨h.start,h.mono,h.past,h.origin,h.initial,fun j hj => by
    rw [← he _ ((h.past j hj).trans hj.le),h.update j hj]⟩

omit [Fintype κ] in
theorem Euler.unique {v : ℕ → κ → ℝ} (h : Euler n b t q z y) (h' : Euler n b t q z v)
    (he : y 0 = v 0) : ∀ i ≤ n, y i = v i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => exact he
    | succ i =>
      have hi' : i < n := hi
      rw [h.update i hi',h'.update i hi',ih i (by omega) hi'.le,
        ih (q i) (Nat.lt_succ.mpr (h.past _ hi')) ((h.past _ hi').trans hi'.le)]

def localCost (K : ℝ≥0) (b : (κ → ℝ) → (κ → ℝ)) (T M : ℝ) :=
  cost K T (‖b 0‖ + K*(M+1))

theorem matched_upper (hb : LipschitzWith K b) (hM : 0 ≤ M)
    (h : Euler n b t q z y) (hw : Tracked Δ d w n t q z)
    (he : localCost K b T M*d < ε) (he' : ε ≤ 1) (hy : ∀ j ≤ n, ‖y j‖ ≤ M) :
    Matched (flow b (y 0) w) n t y ε := by
  let c := b ∘ clip (M+1)
  have hc : LipschitzWith K c := by simpa [c] using hb.comp (clip_lipschitz (M+1))
  have hu : ∀ x, ‖c x‖ ≤ ‖b 0‖ + K*(M+1) :=
    fun x => local_drift hb (clip_bound (by positivity) x)
  have h' : Euler n c t q z y := h.change fun j hj => by
    simp [c,clip_eq ((hy j hj).trans (show M ≤ M+1 by linarith))]
  have hh := tracked_error hc hu h' hw he
  have hf : flow c (y 0) w = flow b (y 0) w := by
    apply flow_change hc hb
    intro s
    obtain ⟨j,hj,hjs⟩ := hh.2.1 s
    have hr := norm_le_norm_add_norm_sub (y j) (flow c (y 0) w s)
    rw [← dist_eq_norm_sub] at hr
    exact congrArg b (clip_eq (hr.trans (add_le_add (hy _ hj) (hjs.le.trans he'))))
  rwa [← hf]

/-- Clipped drift grid from prescribed cumulative inputs. -/
def simulate (b : (κ → ℝ) → (κ → ℝ)) (t : ℕ → Time T) (q : ℕ → ℕ)
    (z : ℕ → κ → ℝ) (x : κ → ℝ) (j : ℕ) : κ → ℝ :=
  match j with
  | 0 => x
  | i+1 => 0 ⊔ (simulate b t q z x i + (z (i+1)-z i) +
      stepSize t i • b (simulate b t q z x (min (q i) i)))
termination_by j
decreasing_by all_goals omega

omit [Fintype κ] in
theorem Euler.with_drift (h : Euler n b t q z y) (c : (κ → ℝ) → (κ → ℝ)) :
    Euler n c t q z (simulate c t q z (y 0)) := by
  refine ⟨h.start,h.mono,h.past,h.origin,by rw [simulate]; exact h.initial,?_⟩
  intro i hi
  rw [simulate,min_eq_left (h.past i hi)]

theorem matched_lower (hb : LipschitzWith K b) (hM : 0 ≤ M)
    (h : Euler n b t q z y) (hw : Tracked Δ d w n t q z)
    (he : localCost K b T M*d < ε) (he' : ε ≤ 1) (hy : ∀ s, ‖flow b (y 0) w s‖ ≤ M) :
    Matched (flow b (y 0) w) n t y ε := by
  let c := b ∘ clip (M+1)
  have hc : LipschitzWith K c := by simpa [c] using hb.comp (clip_lipschitz (M+1))
  have hu : ∀ x, ‖c x‖ ≤ ‖b 0‖ + K*(M+1) :=
    fun x => local_drift hb (clip_bound (by positivity) x)
  let v := simulate c t q z (y 0)
  have hv : Euler n c t q z v := h.with_drift c
  have heq : v 0 = y 0 := by unfold v; rw [simulate]
  have hf : flow b (y 0) w = flow c (y 0) w := by
    refine flow_change hb hc fun s => ?_
    exact congrArg b (clip_eq ((hy s).trans (show M ≤ M+1 by linarith))).symm
  have hh := tracked_error hc hu hv hw he
  rw [heq,← hf] at hh
  have h' : Euler n b t q z v := hv.change fun i hi => by
    have hr := norm_le_norm_add_norm_sub (flow b (y 0) w (t i)) (v i)
    rw [← dist_eq_norm_sub,dist_comm] at hr
    exact congrArg b (clip_eq (hr.trans (add_le_add (hy _) ((hh.1 i hi).le.trans he'))))
  have hvy := h.unique h' heq.symm
  refine ⟨fun i hi => by rw [hvy i hi]; exact hh.1 i hi,?_,?_⟩
  · intro s
    obtain ⟨i,hi,hu⟩ := hh.2.1 s
    exact ⟨i,hi,by rw [hvy i hi]; exact hu⟩
  · intro s hs
    rw [hvy n le_rfl]
    exact hh.2.2 s hs

theorem matched_of_slow (hb : LipschitzWith K b) (hM : 0 ≤ M)
    (h : Euler n b t q z y) (hw : Tracked Δ d w n t q z)
    (he : localCost K b T M*d < ε) (he' : ε ≤ 1)
    (hy : (∀ j ≤ n, ‖y j‖ ≤ M) ∨ ∀ s, ‖flow b (y 0) w s‖ ≤ M) :
    Matched (flow b (y 0) w) n t y ε :=
  hy.elim (matched_upper hb hM h hw he he') (matched_lower hb hM h hw he he')

end RenewableSelfRevision.Nonlinear
