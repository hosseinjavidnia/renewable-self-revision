import RenewableSelfRevision.Leak.Slack

/-! Compactness and joint continuity of the one-sided optimum above the
minimum shortfall. No unobserved mark direction is needed. -/
noncomputable section
namespace RenewableSelfRevision.Leak
open Wiener Nonlinear RobinPass Set Filter Topology MeasureTheory Real
open scoped NNReal Classical
variable {ℓ a δ M : ℝ}

theorem shifted_joint (hl : 0 ≤ ℓ) (ha : 0 < a) (δ z : ℝ) :
    ContinuousAt (fun p : (ℝ × ℝ) × ℝ => shifted ℓ p.1.1 p.1.2 p.2)
      ((a,δ),z) := by
  let f (p : (ℝ × ℝ) × ℝ) := (p.1.1/a,price p.2)
  have hc : Continuous f := by unfold f price; fun_prop
  have he : f ((a,δ),z) = (1,price z) := by simp [f,ha.ne']
  have h := pressure_joint (domain ha) L X rank (drain_lip hl) (drain_ordered hl) one_pos (price z)
  rw [← he] at h
  refine ((h.comp hc.continuousAt).add
    (continuous_snd.mul (continuous_snd.comp continuous_fst)).continuousAt).congr ?_
  filter_upwards [continuousAt_const.eventually_lt (continuous_fst.comp continuous_fst).continuousAt
    (show (0:ℝ) < (((a,δ),z) : (ℝ × ℝ) × ℝ).1.1 from ha)] with p hp
  simp only [Function.comp_def,f,shifted,P,box_scale a (div_pos (show 0 < p.1.1 from hp) ha),div_mul_cancel₀ _ ha.ne']

theorem compact_minimum (hl : 0 ≤ ℓ) (ha : 0 < a) (hM : 0 ≤ M)
    (hu : ∀ z, M < z → 0 < shifted ℓ a δ z) :
    (∃ z ∈ Icc 0 M, shifted ℓ a δ z = optimum ℓ a δ) ∧
    (∀ z ≥ 0, optimum ℓ a δ ≤ shifted ℓ a δ z) ∧
    (∀ z ≥ 0, shifted ℓ a δ z = optimum ℓ a δ → z ≤ M) := by
  obtain ⟨z,hz,h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hM)
    (shifted_continuous hl ha δ).continuousOn
  rw [isMinOn_iff] at h
  have hn := (h 0 ⟨le_rfl,hM⟩).trans_lt (negative hl ha δ)
  have he (y : ℝ) (hy : 0 ≤ y) : shifted ℓ a δ z ≤ shifted ℓ a δ y := by
    rcases le_or_gt y M with h' | h'
    · exact h y ⟨hy,h'⟩
    exact (hn.trans (hu y h')).le
  have hi : optimum ℓ a δ = shifted ℓ a δ z :=
    ciInf_eq_of_forall_ge_of_forall_gt_exists_lt (fun y : Ici (0:ℝ) => he y.val y.property)
      (fun _ hw => ⟨⟨z,hz.1⟩,hw⟩)
  rw [hi]
  exact ⟨⟨z,hz,rfl⟩,he,fun v _ hv => le_of_not_gt fun h' => (hu v h').not_ge (hv.le.trans hn.le)⟩

variable (hl : 0 < ℓ) (ha : 0 < a) (hd : ℓ*(1-a) < δ)
include hl ha hd

theorem bounded :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (a,δ),
      (∃ z ∈ Icc 0 M, shifted ℓ p.1 p.2 z = optimum ℓ p.1 p.2) ∧
      (∀ z ≥ 0, optimum ℓ p.1 p.2 ≤ shifted ℓ p.1 p.2 z) ∧
      (∀ z ≥ 0, shifted ℓ p.1 p.2 z = optimum ℓ p.1 p.2 → z ≤ M) := by
  obtain ⟨a₀,δ₀,c,R,h₀,ha₀,hδ₀,hc,hR,he⟩ := slack hl ha hd
  refine ⟨R/c,by positivity,?_⟩
  have hu : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,δ), a₀ < p.1 ∧ δ₀ < p.2 :=
    (continuousAt_const.eventually_lt continuous_fst.continuousAt ha₀).and
      (continuousAt_const.eventually_lt continuous_snd.continuousAt hδ₀)
  filter_upwards [hu] with p hp
  refine compact_minimum hl.le (h₀.trans hp.1) (by positivity) ?_
  intro z hz
  have hn : 0 < z := lt_trans (by positivity) hz
  exact lt_of_lt_of_le (sub_pos.mpr (by linarith [(div_lt_iff₀ hc).mp hz]))
    (he p.1 hp.1.le p.2 hp.2.le z hn.le)

theorem minimum :
    (∃ z ≥ 0, shifted ℓ a δ z = optimum ℓ a δ) ∧
      (∀ z ≥ 0, optimum ℓ a δ ≤ shifted ℓ a δ z) := by
  obtain ⟨_,_,he⟩ := bounded hl ha hd
  obtain ⟨⟨z,hz,h⟩,hh,_⟩ := he.self_of_nhds
  exact ⟨⟨z,hz.1,h⟩,hh⟩

theorem optimum_negative : optimum ℓ a δ < 0 :=
  ((minimum hl ha hd).2 0 le_rfl).trans_lt (negative hl.le ha δ)

theorem optimum_continuous :
    ContinuousAt (fun p : ℝ × ℝ => optimum ℓ p.1 p.2) (a,δ) := by
  obtain ⟨M,_,he⟩ := bounded hl ha hd
  obtain ⟨⟨z,hz,hz'⟩,hu,_⟩ := he.self_of_nhds
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hv : ∀ᶠ p : ℝ × ℝ in 𝓝 (a,δ), ∀ v ∈ Icc 0 M,
      dist (shifted ℓ a δ v) (shifted ℓ p.1 p.2 v) < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro v _
    exact (((shifted_continuous hl.le ha δ).comp continuous_snd).continuousAt.dist
      (shifted_joint hl.le ha δ v)).eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [he,hv] with p hp hh
  obtain ⟨⟨v,hv,hv'⟩,hu',_⟩ := hp
  have h := hh z hz
  have h' := hh v hv
  rw [Real.dist_eq,abs_lt] at h h' ⊢
  constructor <;> linarith [hu v hv.1,hu' z hz.1]

end RenewableSelfRevision.Leak
