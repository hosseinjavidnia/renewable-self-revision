import RenewableSelfRevision.HistoricalFieldAudit.All
import Mathlib.Topology.MetricSpace.Contracting

/-! Positive constant-preserving strongly continuous heat operators, with time
extended to the real line for integration. Only nonnegative times are composed. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory Filter Set Topology Real
open scoped NNReal

abbrev Profile (K : Type*) [TopologicalSpace K] := C(K,ℝ)

structure Heat (K : Type*) [TopologicalSpace K] [CompactSpace K] where
  T : ℝ → Profile K →L[ℝ] Profile K
  zero : ∀ f, T 0 f = f
  comp : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ f, T s (T t f) = T (s+t) f
  pos : ∀ t : ℝ, 0 ≤ t → ∀ f, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T t f x
  one : ∀ t : ℝ, 0 ≤ t → T t 1 = 1
  strong : ∀ f, Continuous (fun t => T t f)

namespace Heat
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] (P : Heat K)

theorem mono {t : ℝ} (ht : 0 ≤ t) {f g : Profile K} (h : ∀ x, f x ≤ g x) (x : K) :
    P.T t f x ≤ P.T t g x := by
  have he := P.pos t ht (g-f) (fun y => sub_nonneg.mpr (h y)) x
  rw [map_sub,ContinuousMap.sub_apply] at he
  exact sub_nonneg.mp he

theorem fixed_constant {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    P.T t (ContinuousMap.const K u) = ContinuousMap.const K u := by
  have h : ContinuousMap.const K u = u • (1 : Profile K) := by ext; simp
  rw [h,map_smul,P.one t ht]

theorem interval {t : ℝ} (ht : 0 ≤ t) {f : Profile K} {u v : ℝ} (h : ∀ x, f x ∈ Icc u v)
    (x : K) : P.T t f x ∈ Icc u v := by
  have h1 := P.mono ht (f:=ContinuousMap.const K u) (g:=f) (fun y => (h y).1) x
  have h2 := P.mono ht (f:=f) (g:=ContinuousMap.const K v) (fun y => (h y).2) x
  rw [P.fixed_constant ht] at h1 h2
  exact ⟨h1,h2⟩

theorem norm_le {t : ℝ} (ht : 0 ≤ t) (f : Profile K) : ‖P.T t f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro x
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (P.interval ht (f:=f) (fun y => abs_le.mp
    (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm y)) x)

variable (β : ℝ)

def damp (t : ℝ) : Profile K →L[ℝ] Profile K := exp (-β*t) • P.T t
def flow (g : Profile K) (t : ℝ) (f : Profile K) :=
  P.damp β t f + ∫ s in (0:ℝ)..t, P.damp β s g

@[simp] theorem damp_zero (f : Profile K) : P.damp β 0 f = f := by simp [damp,P.zero]
@[simp] theorem flow_zero (g f : Profile K) : P.flow β g 0 f = f := by simp [flow]

theorem damp_comp {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : Profile K) :
    P.damp β s (P.damp β t f) = P.damp β (s+t) f := by
  simp only [damp,ContinuousLinearMap.smul_apply,map_smul,P.comp s t hs ht,
    smul_smul,mul_add,exp_add]
  rw [mul_comm (exp _)]

theorem damp_cont (f : Profile K) : Continuous (fun t => P.damp β t f) :=
  (show Continuous (fun t => exp (-β*t)) by fun_prop).smul (P.strong f)

theorem forcing_deriv (g : Profile K) (t : ℝ) :
    HasDerivAt (fun v => ∫ s in (0:ℝ)..v, P.damp β s g) (P.damp β t g) t :=
  intervalIntegral.integral_hasDerivAt_right ((P.damp_cont β g).intervalIntegrable 0 t)
    (P.damp_cont β g).aestronglyMeasurable.stronglyMeasurableAtFilter
    (P.damp_cont β g).continuousAt

theorem flow_cont (g f : Profile K) : Continuous (fun t => P.flow β g t f) :=
  (P.damp_cont β f).add (continuous_iff_continuousAt.mpr fun t =>
    (P.forcing_deriv β g t).continuousAt)

theorem flow_comp (g : Profile K) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (f : Profile K) :
    P.flow β g s (P.flow β g t f) = P.flow β g (s+t) f := by
  have hi := (P.damp_cont β g).intervalIntegrable (μ:=volume) 0 t
  have e : P.damp β s (∫ u in (0:ℝ)..t, P.damp β u g) =
      ∫ u in s..s+t, P.damp β u g := by
    rw [← (P.damp β s).intervalIntegral_comp_comm hi]
    have he := intervalIntegral.integral_comp_add_left (a:=0) (b:=t)
      (fun u => P.damp β u g) s
    rw [add_zero] at he
    rw [← he]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ht] at hx
    exact P.damp_comp β hs hx.1 g
  unfold flow
  rw [map_add,P.damp_comp β hs ht,e,add_assoc,add_comm
    (∫ u in s..s+t, P.damp β u g),intervalIntegral.integral_add_adjacent_intervals
      ((P.damp_cont β g).intervalIntegrable _ _)
      ((P.damp_cont β g).intervalIntegrable _ _)]

theorem stability (g : Profile K) {t : ℝ} (ht : 0 ≤ t) (x y : Profile K) :
    ‖P.flow β g t x - P.flow β g t y‖ ≤ exp (-β*t)*‖x-y‖ := by
  rw [flow,flow,add_sub_add_right_eq_sub,← map_sub,damp,
    ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (P.norm_le ht _) (exp_pos _).le

theorem steady (g : Profile K) (hb : 0 < β) :
    ∃! y, ∀ t ≥ 0, P.flow β g t y = y := by
  let q : ℝ≥0 := ⟨exp (-β*1),(exp_pos _).le⟩
  have hc : ContractingWith q (P.flow β g 1) := by
    refine ⟨show exp (-β*1) < 1 by rw [exp_lt_one_iff,mul_one]; linarith,
      LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm,dist_eq_norm]
    exact P.stability β g zero_le_one x y
  let y := ContractingWith.fixedPoint _ hc
  have hy : P.flow β g 1 y = y := hc.fixedPoint_isFixedPt
  refine ⟨y,fun t ht => hc.fixedPoint_unique ?_,fun z hz => hc.fixedPoint_unique (hz 1 zero_le_one)⟩
  change P.flow β g 1 (P.flow β g t y) = P.flow β g t y
  rw [P.flow_comp β g zero_le_one ht,add_comm,← P.flow_comp β g ht zero_le_one,hy]

end Heat
end RenewableSelfRevision.HistoricalFieldClosure
