import RenewableSelfRevision.Heat.Time

/-! Exact composition identity for survival at the end of two time
intervals. The second starting deficit is the first terminal deficit. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Wiener RobinPass MeasureTheory Filter Topology Set
open scoped NNReal Classical
variable {v s t x : ℝ}

def flag (v t x : ℝ) := (live v t x).indicator (fun _ => (1:ℝ))
def flow (v s t : ℝ) := (live v s 0).indicator
  (fun z => u v t (position (R v) 0 z s))

theorem flag_int (v x : ℝ) (ht : 0 ≤ t) : Integrable (flag v t x) (law L) :=
  (integrable_const _).indicator (live_measurable v x ht)

theorem flag_eq (hv : 0 < v) (ht : 0 < t) (hx : x ∈ Icc 0 1) :
    (∫ z, flag v t x z ∂law L) = u v t x := by
  rw [flag,integral_indicator (live_measurable v x ht.le),
    setIntegral_const,smul_eq_mul,mul_one,u_live hv ht hx]

theorem live_end (hs : 0 ≤ s) {z : C(ℝ≥0,ℝ)} (h : z ∈ live v s 0) :
    position (R v) 0 z s ∈ Icc 0 1 :=
  ⟨position_nn _ _ _ hs,h.1 _ (right_mem_Icc.mpr hs)⟩

theorem live_splice (hs : 0 ≤ s) (ht : 0 ≤ t) (z y : C(ℝ≥0,ℝ)) :
    splice s.toNNReal (z,y) ∈ live v (s+t) 0 ↔
      z ∈ live v s 0 ∧ y ∈ live v t (position (R v) 0 z s) := by
  constructor
  · intro h
    refine ⟨⟨fun r hr => ?_,mem_univ _⟩,⟨fun r hr => ?_,mem_univ _⟩⟩
    · rw [← position_first _ _ _ y hr.2]
      exact h.1 _ ⟨hr.1,by linarith [hr.2]⟩
    · rw [← position_last _ _ _ _ hs hr.1]
      exact h.1 _ ⟨add_nonneg hs hr.1,add_le_add_left hr.2 s⟩
  · exact fun h => admissible_join _ _ z y hs ht h.1 h.2

theorem flow_eq (hv : 0 < v) (hs : 0 < s) (ht : 0 < t) (z : C(ℝ≥0,ℝ)) :
    flow v s t z = ∫ y, flag v (s+t) 0 (splice s.toNNReal (z,y)) ∂law L := by
  by_cases hz : z ∈ live v s 0
  · rw [flow,indicator_of_mem hz,← flag_eq hv ht (live_end hs.le hz)]
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [flag,indicator,live_splice hs.le ht.le,hz,true_and])
  · rw [flow,indicator_of_notMem hz]
    simp [flag,indicator,live_splice hs.le ht.le,hz]

theorem flow_int (hv : 0 < v) (hs : 0 < s) (ht : 0 < t) :
    Integrable (flow v s t) (law L) := by
  have hp := splice_law L s.toNNReal
  have hi : Integrable (flag v (s+t) 0) (((law L).prod (law L)).map (splice s.toNNReal)) :=
    hp.map_eq.symm ▸ flag_int v 0 (add_pos hs ht).le
  rw [show flow v s t = _ from funext (flow_eq hv hs ht)]
  exact (hi.comp_measurable hp.measurable).integral_prod_left

theorem u_flow (hv : 0 < v) (hs : 0 < s) (ht : 0 < t) :
    u v (s+t) 0 = ∫ z, flow v s t z ∂law L := by
  rw [← flag_eq hv (add_pos hs ht) (left_mem_Icc.mpr zero_le_one),
    Coefficient.splice_integral L s (flag_int v 0 (add_pos hs ht).le)]
  exact integral_congr_ae (Eventually.of_forall fun z => (flow_eq hv hs ht z).symm)

def near (v s ε : ℝ) := {z ∈ live v s 0 | position (R v) 0 z s ≤ ε}

theorem near_measurable (v ε : ℝ) (hs : 0 ≤ s) : MeasurableSet (near v s ε) :=
  (live_measurable _ _ hs).inter (measurableSet_le (position_continuous _ _ hs).measurable
    measurable_const)

theorem near_pos (hv : 0 < v) (hs : 0 < s) {ε : ℝ} (he : 0 < ε) :
    0 < (law L).real (near v s ε) := by
  let d := min 1 ε / (2 * Real.sqrt v)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨A,_,hA⟩ := Coefficient.wiener_small_ball L hd
  refine (Real.exp_pos _).trans_le ((hA s hs.le).trans (measureReal_mono ?_))
  intro z hz
  have hu (t : ℝ) (ht : t ∈ Icc 0 s) :
      |LogConcave.uses (Upper.resources (R v)) z t (.inr ())| ≤ min 1 ε / 2 := by
    change |Real.sqrt v * (z t.toNNReal - z 0)| ≤ _
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hh := hz t ht
    rw [Real.norm_eq_abs] at hh
    exact (mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)).trans_eq (by unfold d; field_simp)
  have hb (t : ℝ) (ht : t ∈ Icc 0 s) : position (R v) 0 z t ≤ min 1 ε := by
    apply (Coefficient.reflected_le_iff
      (Coefficient.useHistory_bdd (Upper.resources (R v)) z t _)).mpr
    have hh := (abs_le.mp (hu t ht)).2
    constructor
    · linarith [show 0 < min 1 ε by positivity]
    · rintro _ ⟨r,hr,rfl⟩
      linarith [(abs_le.mp (hu r ⟨hr.1,hr.2.trans ht.2⟩)).1]
  exact ⟨⟨fun t ht => (hb t ht).trans (min_le_left ..),mem_univ _⟩,
    (hb s (right_mem_Icc.mpr hs.le)).trans (min_le_right ..)⟩

end RenewableSelfRevision.Heat
