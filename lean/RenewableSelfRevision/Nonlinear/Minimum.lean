import RenewableSelfRevision.Nonlinear.Coercive

/-! Compactness and existence of minimizers. Only the residual rank
condition is used beyond the assumptions for unpriced survival. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real Filter Topology Metric
open scoped NNReal Classical
variable {κ ι E V : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}

theorem inside_min {f : V → ℝ} {M : ℝ} (hm : 0 ≤ M) (hc : Continuous f)
    (hu : ∀ z, M < ‖z‖ → f 0 < f z) :
    (∃ z ∈ closedBall (0:V) M, f z = ⨅ y, f y) ∧
    (∀ z, (⨅ y, f y) ≤ f z) ∧ (∀ z, f z = (⨅ y, f y) → ‖z‖ ≤ M) := by
  have h0 := mem_closedBall_self (x:=(0:V)) hm
  obtain ⟨z,hz,he⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,h0⟩ hc.continuousOn
  rw [isMinOn_iff] at he
  have h (y : V) : f z ≤ f y := by
    rcases le_or_gt ‖y‖ M with hy | hy
    · exact he y (by simpa using hy)
    exact (he 0 h0).trans (hu y hy).le
  have hi := ciInf_eq_of_forall_ge_of_forall_gt_exists_lt h (fun _ hw => ⟨z,hw⟩)
  rw [hi]
  exact ⟨⟨z,hz,rfl⟩,h,fun y hy => le_of_not_gt fun h' => (hu y h').not_ge (hy.le.trans (h 0))⟩

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  (L : (ι → ℝ) →L[ℝ] E) (X : E →L[ℝ] (κ → ℝ))
  (P : V →ₗ[ℝ] (E →L[ℝ] ℝ)) (hs : Function.Surjective (X.comp L))
  (hr : ResidualRank L X P) (hb : LipschitzWith K b) (ho : Ordered b) (hg : Domain G)

def minRate (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (P : V →ₗ[ℝ] (E →L[ℝ] ℝ)) :=
  ⨅ z, pressure L X b G (P z)

include hs hr hb ho hg

theorem bounded_minima :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ a : ℝ in 𝓝 1,
      (∃ z ∈ closedBall (0:V) M,
        pressure L X b (Upper.dilate a G) (P z) = minRate L X b (Upper.dilate a G) P) ∧
      (∀ z, minRate L X b (Upper.dilate a G) P ≤ pressure L X b (Upper.dilate a G) (P z)) ∧
      (∀ z, pressure L X b (Upper.dilate a G) (P z) = minRate L X b (Upper.dilate a G) P → ‖z‖ ≤ M) := by
  obtain ⟨c,R,hc,hR,he⟩ := coercive_uniform L X P hs hr hb ho hg
  refine ⟨√(R/c),by positivity,?_⟩
  filter_upwards [eventually_gt_nhds one_pos,he] with a ha hu
  have hd := hg.dilate ha
  refine inside_min (f:=fun z => pressure L X b (Upper.dilate a G) (P z)) (by positivity)
    ((pressure_continuous hd L X hs hb ho).comp P.continuous_of_finiteDimensional) ?_
  intro z hz
  dsimp only
  rw [map_zero,pressure_zero L X hs hb ho hd]
  refine lt_of_le_of_lt (neg_nonpos.mpr (loss_nonneg _ hs hb ho hd)) (lt_of_lt_of_le ?_ (hu z))
  rw [sub_pos,mul_comm,← div_lt_iff₀ hc]
  nlinarith [Real.sq_sqrt (show 0 ≤ R/c by positivity), Real.sqrt_nonneg (R/c)]

theorem minimum :
    (∃ z, pressure L X b G (P z) = minRate L X b G P) ∧
      (∀ z, minRate L X b G P ≤ pressure L X b G (P z)) := by
  obtain ⟨_,_,he⟩ := bounded_minima L X P hs hr hb ho hg
  obtain ⟨⟨z,_,hz⟩,h,_⟩ := he.self_of_nhds
  simp [Upper.dilate] at hz h
  exact ⟨⟨z,hz⟩,h⟩

theorem rate_negative (j : κ) : minRate L X b G P < 0 := by
  refine lt_of_le_of_lt ((minimum L X P hs hr hb ho hg).2 0) ?_
  rw [map_zero]
  exact zero_negative L X hs hb ho hg j

theorem rate_tendsto :
    Tendsto (fun a => minRate L X b (Upper.dilate a G) P) (𝓝 1) (𝓝 (minRate L X b G P)) := by
  obtain ⟨M,_,he⟩ := bounded_minima L X P hs hr hb ho hg
  obtain ⟨⟨z,hz,hz'⟩,hl,_⟩ := he.self_of_nhds
  have hd : Upper.dilate 1 G = G := by ext x; simp [Upper.dilate]
  rw [hd] at hz' hl
  have hu := pressure_uniform hg L X hs hb ho (isCompact_closedBall (0:V) M)
    P.continuous_of_finiteDimensional
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he,tendstoUniformlyOn_iff.mp hu ε hε] with a ha h
  obtain ⟨⟨v,hv,hv'⟩,hl',_⟩ := ha
  have hu' := h v hv
  have hl'' := h z hz
  rw [Real.dist_eq,abs_lt] at hu' hl'' ⊢
  constructor <;> linarith [hl v,hl' z]

end RenewableSelfRevision.Nonlinear
