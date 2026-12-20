import RenewableSelfRevision.RobinPass.Process

/-! Composition at a fixed deterministic time on the original weighted
law. The second segment starts from the actual reflected position. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Wiener Coefficient LogConcave Service Upper MeasureTheory Filter Topology Set
open scoped NNReal
variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (R : E →L[ℝ] (Unit → ℝ)) (D : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ)
  {T S w c : ℝ} (x : ℝ) {H K : Set ℝ}

def reward (T w x : ℝ) (H : Set ℝ) :=
  (admissible R T w x H).indicator (fun u => Real.exp (mark g T u))

def episode (T w x : ℝ) (H : Set ℝ) :=
  ∫ u, reward R g T w x H u ∂law D

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem reward_nn (T w x : ℝ) (H : Set ℝ) (u : C(ℝ≥0,E)) :
    0 ≤ reward R g T w x H u := Set.indicator_nonneg (fun _ _ => Real.exp_nonneg _) _

omit [CompleteSpace E] in
theorem reward_integrable (w : ℝ) (ht : 0 ≤ T) (hH : MeasurableSet H) :
    Integrable (reward R g T w x H) (law D) :=
  (exp_mark_integrable g D T).indicator (admissible_measurable R x ht hH)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem reward_splice (hs : 0 ≤ S) (ht : 0 ≤ T) (w : ℝ) (H K : Set ℝ)
    (u v : C(ℝ≥0,E)) :
    reward R g S w x K u * reward R g T w (position R x u S) H v ≤
      reward R g (S+T) w x H (splice S.toNNReal (u,v)) := by
  by_cases hu : u ∈ admissible R S w x K
  · by_cases hv : v ∈ admissible R T w (position R x u S) H
    · simp only [reward,indicator_of_mem hu,indicator_of_mem hv,
        indicator_of_mem (admissible_join R x u v hs ht hu hv),mark,splice_last u v hs ht,
        map_add,Real.exp_add,le_refl]
    · rw [show reward R g T w (position R x u S) H v = 0 from indicator_of_notMem hv _,mul_zero]
      exact reward_nn ..
  · rw [show reward R g S w x K u = 0 from indicator_of_notMem hu _,zero_mul]
    exact reward_nn ..

theorem episode_join (hs : 0 ≤ S) (ht : 0 ≤ T) (hH : MeasurableSet H)
    (hc : 0 ≤ c) (h : ∀ y ∈ K, c ≤ episode R D g T w y H) :
    episode R D g S w x K * c ≤ episode R D g (S+T) w x H := by
  have hf := reward_integrable R D g x w (add_nonneg hs ht) hH
  have hp := splice_law D S.toNNReal
  have hi : Integrable (reward R g (S+T) w x H)
      (((law D).prod (law D)).map (splice S.toNNReal)) := hp.map_eq.symm ▸ hf
  have hj := hi.comp_measurable hp.measurable
  rw [episode,episode,splice_integral D S hf,← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    mul_nonneg (reward_nn ..) hc) hj.integral_prod_left ?_
  filter_upwards [hj.prod_right_ae] with u hu
  by_cases ha : u ∈ admissible R S w x K
  · refine (mul_le_mul_of_nonneg_left (h _ ha.2) (reward_nn ..)).trans ?_
    rw [episode,← integral_const_mul]
    exact integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      mul_nonneg (reward_nn ..) (reward_nn ..)) hu
      (Eventually.of_forall (reward_splice R g x hs ht w H K u))
  · rw [reward,indicator_of_notMem ha,zero_mul]
    exact integral_nonneg fun _ => reward_nn ..

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem episode_nn (T w x : ℝ) (H : Set ℝ) : 0 ≤ episode R D g T w x H :=
  integral_nonneg fun _ => reward_nn ..

omit [CompleteSpace E] in
theorem episode_mono {U a y : ℝ} {K : Set ℝ}
    (hu : 0 ≤ U) (hK : MeasurableSet K)
    (h : admissible R U w x H ⊆ admissible R U a y K) :
    episode R D g U w x H ≤ episode R D g U a y K := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => reward_nn ..)
    (reward_integrable R D g y a hu hK) (Eventually.of_forall fun u => ?_)
  by_cases ha : u ∈ admissible R U w x H
  · simp [reward,ha,h ha]
  · rw [reward,indicator_of_notMem ha]
    exact reward_nn ..

end RenewableSelfRevision.RobinPass
