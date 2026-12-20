import RenewableSelfRevision.Wiener.Support
import Mathlib.Tactic.Module

/-!
Every uniform tube around a linear chord in the image of L has positive
mass. Repeating two copies of a compressed support path holds its endpoint
fixed and halves its maximum deviation from its own chord.
-/
noncomputable section
namespace RenewableSelfRevision.Wiener
open ProbabilityTheory MeasureTheory
open scoped NNReal Topology

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def line (x : E) : C(ℝ≥0,E) := ⟨fun t => (t:ℝ) • x,by fun_prop⟩
def tube (x : E) (ε : ℝ) : Set C(ℝ≥0,E) :=
  {w | ∀ t : ℝ≥0, t ≤ 1 → ‖w t - (t:ℝ) • x‖ < ε}

theorem tube_open (x : E) (ε : ℝ) : IsOpen (tube x ε) := by
  let f (w : C(ℝ≥0,E)) := w-line x
  have hf : Continuous f := continuous_id.sub continuous_const
  have h := ContinuousMap.isOpen_setOf_mapsTo
    (isCompact_Icc (a:=(0:ℝ≥0)) (b:=1)) (Metric.isOpen_ball (x:=(0:E)) (ε:=ε))
  convert h.preimage hf using 1
  ext w
  simp [tube,Set.MapsTo,f,line,Metric.mem_ball]

theorem repeat_one (w : C(ℝ≥0,E)) : repeatHalf w 1 = w 1 := by
  have h : (1:ℝ≥0)-1/2 = 1/2 := by
    apply NNReal.eq
    rw [NNReal.coe_sub (by norm_num)]
    norm_num
  have e : (2:ℝ≥0)*(1/2) = 1 := by norm_num
  simp only [repeatHalf,splice,half,amplify,speed,ContinuousMap.coe_mk,h,
    min_eq_right (by norm_num : (1/2:ℝ≥0) ≤ 1),e]
  module

theorem repeat_bound {w : C(ℝ≥0,E)} (hw : w 0 = 0)
    {r : ℝ} (h : ∀ t : ℝ≥0, t ≤ 1 → ‖w t - (t:ℝ) • w 1‖ ≤ r)
    (t : ℝ≥0) (ht : t ≤ 1) :
    ‖repeatHalf w t - (t:ℝ) • w 1‖ ≤ r/2 := by
  have z : ∃ u : ℝ≥0, u ≤ 1 ∧ repeatHalf w t - (t:ℝ) • w 1 =
      (1/2:ℝ) • (w u - (u:ℝ) • w 1) := by
    rcases le_total t (1/2) with small | large
    · refine ⟨2*t,?_,?_⟩
      · exact (mul_le_mul_of_nonneg_left small (zero_le (2:ℝ≥0))).trans (by norm_num)
      · simp only [repeatHalf,splice,half,amplify,speed,ContinuousMap.coe_mk,min_eq_left small,
          tsub_eq_zero_of_le small,mul_zero,hw,smul_zero,add_zero]
        push_cast
        module
    · refine ⟨2*(t-1/2),?_,?_⟩
      · apply NNReal.coe_le_coe.mp
        rw [NNReal.coe_mul,NNReal.coe_sub large]
        have e : (t:ℝ) ≤ 1 := by exact_mod_cast ht
        push_cast
        linarith
      · simp only [repeatHalf,splice,half,amplify,speed,ContinuousMap.coe_mk,min_eq_right large,
          show (2:ℝ≥0)*(1/2) = 1 by norm_num]
        rw [NNReal.coe_mul,NNReal.coe_sub large]
        push_cast
        module
  obtain ⟨u,hu,e⟩ := z
  rw [e,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [h u hu]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] (L : (ι → ℝ) →L[ℝ] E)

theorem chord_approx {w : C(ℝ≥0,E)} (hw : w ∈ (law L).support)
    {r : ℝ} (h : ∀ t : ℝ≥0, t ≤ 1 → ‖w t - (t:ℝ) • w 1‖ ≤ r) (n : ℕ) :
    ∃ z ∈ (law L).support, z 1 = w 1 ∧
      ∀ t : ℝ≥0, t ≤ 1 → ‖z t - (t:ℝ) • w 1‖ ≤ (1/2)^n * r := by
  induction n with
  | zero => exact ⟨w,hw,rfl,by simpa using h⟩
  | succ n ih =>
    obtain ⟨z,hz,he,hb⟩ := ih
    refine ⟨repeatHalf z,repeat_supported L hz,(repeat_one z).trans he,?_⟩
    intro t ht
    rw [← he] at hb ⊢
    exact (repeat_bound (support_zero_at_start L hz) hb t ht).trans_eq (by ring)

theorem tube_pos (v : ι → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < law L (tube (L v) ε) := by
  obtain ⟨w,hw,he⟩ := approximate_endpoint L v (half_pos hε)
  obtain ⟨r,h⟩ := (isCompact_Icc (a:=(0:ℝ≥0)) (b:=1)).exists_bound_of_continuousOn
    (f:=fun t => w t - (t:ℝ) • w 1) (by fun_prop)
  have hr : 0 < max r 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hε) hr)
    (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨z,hz,_,bound⟩ := chord_approx L hw (r:=max r 1)
    (fun t ht => (h t ⟨zero_le _,ht⟩).trans (le_max_left _ _)) n
  apply (Measure.mem_support_iff_forall _).mp hz _ ((tube_open _ _).mem_nhds ?_)
  intro t ht
  have first := (bound t ht).trans_lt ((lt_div_iff₀ hr).mp hn)
  have last : ‖(t:ℝ) • w 1 - (t:ℝ) • L v‖ < ε/2 := by
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg t.coe_nonneg]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast ht)) he
  refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _ ((t:ℝ) • w 1) _) ?_
  linarith only [first,last]

end RenewableSelfRevision.Wiener
