import RenewableSelfRevision.Trace.Data
import RenewableSelfRevision.Multiplier.Range
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-! A closed convex epigraph in the space of the mark current and auxiliary cost. -/
noncomputable section
namespace RenewableSelfRevision.Trace
open Set Filter Topology
open scoped InnerProductSpace
variable {F ι V H : Type*} [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  (D : Data F ι) (L : (ι → ℝ) →ₗ[ℝ] V) (A : V →ₗ[ℝ] H)

def primal (f : F) (w : H) := D.energy f + ‖w‖ ^ 2 / 8

def dual (z : V) (f : F) := D.energy f + ⟪L (D.trace f), z⟫_ℝ / 2 - ‖A z‖ ^ 2 / 2

def epi := {p : V × ℝ | ∃ f w, L (D.trace f) - A.adjoint w = p.1 ∧ primal D f w ≤ p.2}

omit [FiniteDimensional ℝ H] in
theorem convex_sq (x y : H) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  calc
    _ ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
      have hh := norm_add_le (a • x) (b • y)
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,
        abs_of_nonneg hb] at hh
      exact pow_le_pow_left₀ (norm_nonneg _) hh _
    _ ≤ _ := by
      have h' := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖-‖y‖))
      linarith only [h', congrArg (· * (a * ‖x‖ ^2+b * ‖y‖ ^2)) h]

omit [Fintype ι] in
theorem epi_convex : Convex ℝ (epi D L A) := by
  rintro p ⟨f,w,r,s⟩ q ⟨g,y,t,u⟩ a b ha hb h
  obtain ⟨k,hk,hE⟩ := D.mix f g a b ha hb h
  refine ⟨k,a • w + b • y,?_,?_⟩
  · rw [hk,map_add,map_add,map_smul,map_smul,map_smul,map_smul,add_sub_add_comm,
        ← smul_sub,← smul_sub,r,t]
    rfl
  · change _ ≤ a*p.2 + b*q.2
    unfold primal at *
    linarith only [hE, convex_sq w y ha hb h, mul_le_mul_of_nonneg_left s ha,
      mul_le_mul_of_nonneg_left u hb]

theorem epi_closed : IsClosed (epi D L A) := by
  apply isClosed_iff_clusterPt.mpr
  intro p hp
  let K := p.2+1
  let π : ((ι → ℝ) × ℝ) × H → V × ℝ :=
    fun t => (L t.1.1 - A.adjoint t.2, t.1.2 + ‖t.2‖ ^2 / 8)
  have hc : Continuous π := by
    exact ((L.continuous_of_finiteDimensional.comp continuous_fst.fst).sub
      (A.adjoint.continuous_of_finiteDimensional.comp continuous_snd)).prodMk
      (continuous_fst.snd.add ((continuous_snd.norm.pow 2).div_const _))
  have hk := ((D.compact K).prod (isCompact_closedBall (0:H) (Real.sqrt (8*K)))).image hc
  haveI : (𝓝 p ⊓ 𝓟 (epi D L A)).NeBot := hp
  have ht : Tendsto id (𝓝 p ⊓ 𝓟 (epi D L A)) (𝓝 p) := tendsto_id.mono_left inf_le_left
  have hq : ∀ᶠ q in 𝓝 p ⊓ 𝓟 (epi D L A), q ∈ epi D L A :=
    eventually_mem_set.mpr (le_principal_iff.mp inf_le_right)
  have hu := (continuous_snd.continuousAt.tendsto.comp ht).eventually (gt_mem_nhds (show p.2 < K by unfold K; linarith))
  suffices hh : ∀ᶠ q in 𝓝 p ⊓ 𝓟 (epi D L A),
      id q ∈ π '' ({t : (ι → ℝ) × ℝ |
        ∃ f, D.trace f = t.1 ∧ D.energy f ≤ t.2 ∧ t.2 ≤ K}
        ×ˢ Metric.closedBall (0:H) (Real.sqrt (8*K))) by
    obtain ⟨⟨⟨_,r⟩,w⟩,⟨⟨f,ht',he,_⟩,_⟩,rfl⟩ := hk.isClosed.mem_of_tendsto ht hh
    exact ⟨f,w,by simp [π,ht'],add_le_add_right he _⟩
  filter_upwards [hq,hu] with q hq hu
  obtain ⟨f,w,hv,he⟩ := hq
  change q.2 < K at hu
  unfold primal at he
  refine ⟨((D.trace f,q.2-‖w‖ ^2/8),w),⟨⟨f,rfl,?_,?_⟩,?_⟩,?_⟩
  · exact le_sub_iff_add_le.mpr he
  · dsimp; linarith [sq_nonneg ‖w‖]
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact Real.le_sqrt_of_sq_le (by linarith [D.nn f])
  · simp [π,hv]

end RenewableSelfRevision.Trace
