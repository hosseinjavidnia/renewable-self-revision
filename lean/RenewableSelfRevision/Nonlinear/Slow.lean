import RenewableSelfRevision.Nonlinear.Compare

/-! A deterministic modulus condition for a family of physical driving
signals. The bound is uniform over all traces satisfying this condition. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real intervalIntegral
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T : ℝ} {n : ℕ} {Δ d M ε : ℝ}
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {t : ℕ → Time T} {q : ℕ → ℕ}
  {z y : ℕ → κ → ℝ} {w v : Path κ T} {x : κ → ℝ}

structure Tracked (Δ d : ℝ) (w : Path κ T) (n : ℕ) (t : ℕ → Time T)
    (q : ℕ → ℕ) (z : ℕ → κ → ℝ) : Prop where
  nn : 0 ≤ Δ
  time_le : Δ ≤ d
  mesh : Mesh n t q Δ
  end_le : T-(t n).val ≤ Δ
  drive : ∀ i ≤ n, dist (z i) (center w (t i)) ≤ d
  osc : Osc w Δ d

theorem osc_integ (hb : Continuous b) (hu : ∀ u, ‖b u‖ ≤ M)
    (v : Path κ T) : Osc (integ b v) d (M*d) := by
  intro r s hs
  rw [dist_eq_norm_sub,integ_apply _ _ hb,integ_apply _ _ hb]
  have hf : Continuous (fun u => b (extend v u)) := hb.comp (extend v).continuous
  rw [integral_interval_sub_left (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  rw [Subtype.dist_eq,Real.dist_eq] at hs
  exact (norm_integral_le_of_norm_le_const (C:=M) (fun _ _ => hu _)).trans
    (mul_le_mul_of_nonneg_left hs ((norm_nonneg _).trans (hu 0)))

theorem osc_drive (hb : Continuous b) (hu : ∀ u, ‖b u‖ ≤ M)
    (hd : Δ ≤ d) (hw : Osc w Δ d) (v : Path κ T) :
    Osc (center w+integ b v) Δ ((1+M)*d) := by
  intro r s hs
  rw [ContinuousMap.add_apply,ContinuousMap.add_apply,add_mul,one_mul]
  refine (dist_add_add_le ..).trans (add_le_add ?_ (osc_integ hb hu v r s (hs.trans hd)))
  rw [center_apply,center_apply,dist_sub_right]
  exact hw r s hs

theorem osc_reflect (h : Osc w d ε) (x : κ → ℝ) :
    Osc (reflect x w) d (2*ε) := by
  intro r s hs
  have ht := r.property.1.trans r.property.2
  have he : dist (stop w r) (stop w s) ≤ ε := by
    refine (ContinuousMap.dist_le (dist_nonneg.trans (h r s hs))).mpr fun t => ?_
    rw [stop_apply,stop_apply]
    apply h
    rw [Subtype.dist_eq,Real.dist_eq]
    change |min r.val t.val - min s.val t.val| ≤ _
    rw [Subtype.dist_eq,Real.dist_eq] at hs
    exact (abs_min_sub_min_le_max ..).trans (max_le hs (by simpa using
      ((abs_nonneg _).trans hs)))
  change dist (reflectionAt x w r) (reflectionAt x w s) ≤ _
  rw [← eval_stop x w ht r,← eval_stop x w ht s]
  exact (ContinuousMap.dist_apply_le_dist (lastTime ht) (f:=reflect x (stop w r))
    (g:=reflect x (stop w s))).trans ((reflect_bound ..).trans (by rw [dist_self,zero_add]; gcongr))

def cost (K : ℝ≥0) (T M : ℝ) := (2+4*(1+M))*exp (2*K*T)

theorem tracked_error (hb : LipschitzWith K b) (hu : ∀ u, ‖b u‖ ≤ M)
    (h : Euler n b t q z y) (hw : Tracked Δ d w n t q z) (he : cost K T M*d < ε) :
    Matched (flow b (y 0) w) n t y ε := by
  have hM := (norm_nonneg _).trans (hu 0)
  have hd := hw.nn.trans hw.time_le
  let v := flow b (y 0) w
  have hp := osc_drive hb.continuous hu hw.time_le hw.osc v
  have hv : Osc v Δ (2*((1+M)*d)) := by
    rw [show v = reflect (y 0) (center w + integ b v) from flow_eq _ _ hb]
    exact osc_reflect hp _
  have hp' : Osc (center w+integ b v) Δ (2*((1+M)*d)) :=
    fun r s hs => (hp r s hs).trans (le_mul_of_one_le_left (by positivity) one_le_two)
  have he' (i : ℕ) (hi : i ≤ n) (s : Time T) (hs : dist (t i) s ≤ Δ) :
      dist (y i) (v s) < ε := by
    refine (dist_triangle _ (v (t i)) _).trans_lt ((add_le_add le_rfl (hv _ _ hs)).trans_lt
      ((h.estimate hb hw.mesh hw.nn (by positivity) hp' hv hw.drive hi).trans_lt ?_))
    rw [dist_self]
    exact lt_of_eq_of_lt (by unfold cost; ring) he
  refine ⟨fun i hi => he' i hi _ (by simpa using hw.nn),?_,?_⟩
  · intro s
    obtain ⟨i,hi,hs⟩ := h.dense hw.mesh hw.nn hw.end_le s
    exact ⟨i,hi,he' i hi s hs⟩
  · intro s hs
    refine he' n le_rfl s ?_
    rw [dist_comm,Subtype.dist_eq,Real.dist_eq,hs,abs_of_nonneg (sub_nonneg.mpr (t n).property.2)]
    exact hw.end_le

end RenewableSelfRevision.Nonlinear
