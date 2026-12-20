import RenewableSelfRevision.Heat.Pole

/-! Strict time decrease at each fixed nonabsorbing start. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Wiener RobinPass MeasureTheory Filter Topology Set
open scoped NNReal Classical
variable {v s t x : ℝ}

theorem split_upper (hv : 0 < v) (hs : 0 < s) (ht : 0 < t) (hx : x ∈ Icc 0 1) :
    u v (s+t) x ≤ u v s x * u v t 0 := by
  rw [← flag_eq hv (add_pos hs ht) hx,← flag_eq hv hs hx,
    Coefficient.splice_integral L s (flag_int v x (add_pos hs ht).le),← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    integral_nonneg fun _ => indicator_nonneg (fun _ _ => zero_le_one) _)
    ((flag_int v x hs.le).mul_const _) (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← flag_eq hv ht (left_mem_Icc.mpr zero_le_one),← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    indicator_nonneg (fun _ _ => zero_le_one) _)
    ((flag_int v 0 ht.le).const_mul _) (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases h : splice s.toNNReal (z,y) ∈ live v (s+t) x
  · have hz : z ∈ live v s x := by
      refine ⟨fun r hr => ?_,mem_univ _⟩
      rw [← position_first _ _ _ y hr.2]
      exact h.1 _ ⟨hr.1,by linarith [hr.2]⟩
    have hy : y ∈ live v t 0 := by
      refine ⟨fun r hr => ?_,mem_univ _⟩
      refine (position_mono _ _ _ (position_nn (R v) x z hs.le)).trans ?_
      rw [← position_last _ _ _ _ hs.le hr.1]
      exact h.1 _ ⟨add_nonneg hs.le hr.1,add_le_add_left hr.2 s⟩
    simp [flag,h,hz,hy]
  · simp only [flag,indicator_of_notMem h]
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem time_strict_interior (hv : 0 < v) (hx : x ∈ Ico 0 1) :
    StrictAntiOn (fun t => u v t x) (Ioi 0) := by
  intro s hs t _ h
  have ht := sub_pos.mpr h
  have he := split_upper hv hs ht (Ico_subset_Icc_self hx)
  rw [add_sub_cancel] at he
  exact he.trans_lt (mul_lt_of_lt_one_right (u_positive hv hs hx) (u_lt_one hv ht))

end RenewableSelfRevision.Heat
