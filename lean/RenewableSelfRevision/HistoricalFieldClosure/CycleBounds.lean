import RenewableSelfRevision.HistoricalFieldClosure.Cycle

/-! Compact-event rates and survival over a fixed holding interval. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldAudit
open scoped NNReal
namespace Cycle
variable {ι : Type*} [Fintype ι]
variable (m : ι → Mode) (c : Fin 6 → ι → ℝ)
    (G : Gate (Unit × (ι → ℝ))) {r : ℝ} (hr : 0 < r)

theorem good_bound (B : ι → ℝ) (hg : ∀ z, 0 < G.read z) :
    ∃ η > 0, ∀ (w : ι → Path), w ∈ Noise.good m B → ∀ u ∈ Icc (0:ℝ) 1,
      ∀ y : ι → ℝ, (∀ j, |y j| ≤ B j) → η ≤ G.read ((),y + Noise.z m w u) := by
  let R (j) := max (B j + Noise.limit m B j) 0
  have hc : Continuous (fun y => G.read ((),y)) :=
    G.hc.comp (continuous_const.prodMk continuous_id)
  have he : (0 : ι → ℝ) ∈ Icc (-R) R :=
    ⟨fun j => neg_nonpos.mpr (le_max_right ..),fun j => le_max_right ..⟩
  obtain ⟨q,_,hq⟩ := (isCompact_Icc (a:=-R) (b:=R)).exists_isMinOn ⟨_,he⟩ hc.continuousOn
  refine ⟨G.read ((),q),hg _,fun w hw u hu y hy => hq ?_⟩
  have hz (j : ι) : |y j + Noise.z m w u j| ≤ R j := by
    refine (abs_add_le ..).trans ((add_le_add (hy j) ?_).trans (le_max_left ..))
    have h := hw j ⟨u,hu.1⟩ (by exact_mod_cast hu.2)
    simpa only [← Noise.z_nn,NNReal.coe_mk] using h
  exact ⟨fun j => (abs_le.mp (hz j)).1,fun j => (abs_le.mp (hz j)).2⟩

theorem survive_lower (hG : ∀ z, G.read z ≤ 1) (i : Fin 6)
    (y : ι → ℝ) {s t : ℝ} (ht : s ≤ t) (w : ι → Path) :
    exp (-(r*(t-s))) ≤ (L m c G hr).R (point m i y s w) t := by
  let A := L m c G hr
  let x := point m i y s w
  have hc : Continuous (A.intensity x) := A.hc x
  have hb (u : ℝ) : A.intensity x u ≤ r := by
    unfold Interlace.intensity A x
    rw [advance,hazard]
    exact mul_le_of_le_one_right hr.le (hG _)
  have hi := intervalIntegral.integral_mono_on (μ:=volume) ht
    (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) (fun u _ => hb u)
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm,
    intervalIntegral.integral_of_le ht] at hi
  exact exp_le_exp.mpr (neg_le_neg hi)

theorem jump_lower {B : ι → ℝ} (hb : ∀ i j, |c i j / (m j).a| ≤ B j)
    (hG : ∀ z, G.read z ≤ 1) (i : Fin 6) {y : ι → ℝ} (hy : ∀ j, |y j| ≤ B j)
    {s u η : ℝ} (he : 0 < η) (hu : s ≤ u) (w : ι → Path)
    (hg : ∀ d : ι → ℝ, (∀ j, |d j| ≤ B j) → η ≤ G.read ((),d + Noise.z m w u)) :
    ENNReal.ofReal (exp (-(r*(u-s))) * (r*η)) ≤ (L m c G hr).p (point m i y s w) u := by
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul (survive_lower m c G hr hG i y hu w) _ (mul_pos hr he).le (exp_pos _).le
  unfold Interlace.intensity
  rw [advance,hazard]
  exact mul_le_mul_of_nonneg_left (hg _ (shift_bound m c hb _ hy hu)) hr.le

end Cycle
end RenewableSelfRevision.HistoricalFieldClosure
