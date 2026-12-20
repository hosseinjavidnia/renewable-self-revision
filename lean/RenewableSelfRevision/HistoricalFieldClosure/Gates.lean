import RenewableSelfRevision.HistoricalFieldClosure.Field

/-! Autonomous bounded signals implementing the two unconsumed external signals
and the uptake-dependent signal on a fixed reference profile. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

structure Gate (X : Type*) [TopologicalSpace X] where
  read : X → ℝ
  B : ℝ
  hc : Continuous read
  bounds : ∀ x, read x ∈ Icc 0 B

variable {K ι : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsProbabilityMeasure μ]

theorem linear_cont : Continuous (linear μ) := by
  refine LipschitzWith.continuous (K:=1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  simpa only [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul] using linear_gap μ x y

theorem signal_cont {k : ℝ} (hk : 0 < k) : Continuous (occupied μ k) := by
  refine LipschitzWith.continuous (K:=1) (LipschitzWith.of_dist_le_mul fun x y => ?_)
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
  exact (occupied_gap μ hk _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))

def external {U : ℝ} (hU : 0 ≤ U) : Gate (Profile K × (Empty → ℝ)) where
  read z := min U (max 0 (linear μ z.1))
  B := U
  hc := continuous_const.min (continuous_const.max ((linear_cont μ).comp continuous_fst))
  bounds _ := ⟨le_min hU (le_max_left _ _),min_le_left _ _⟩

theorem external_eq (P : Heat K) {β a : ℝ} (hb : 0 < β) (ha : 0 < a)
    {g f : Profile K} (hg : ∀ x, a ≤ g x) (hf : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 0 ≤ t) (v : Empty → ℝ) :
    (external μ (show 0 ≤ max ‖f‖ (‖g‖/β) from (norm_nonneg f).trans (le_max_left _ _))).read
      (P.flow β g t f,v) = linear μ (P.flow β g t f) := by
  have he := average_bounds μ P hb ha hg hf le_rfl ht
  simp only [mul_zero,exp_zero,sub_self,mul_zero,zero_div] at he
  exact (congrArg (min _) (max_eq_right he.1)).trans (min_eq_right he.2)

variable [Fintype ι]

def modal {X : Type*} [TopologicalSpace X] {k : ℝ} (hk : 0 < k)
    (w : X → Profile K) (hw : Continuous w) (φ : ι → Profile K) : Gate (X × (ι → ℝ)) where
  read z := occupied μ k (w z.1 + ∑ j, z.2 j • φ j)
  B := 1
  hc := (signal_cont μ hk).comp (by fun_prop)
  bounds z := ⟨(occupied_range μ hk _).1.le,(occupied_range μ hk _).2.le⟩

end RenewableSelfRevision.HistoricalFieldClosure
