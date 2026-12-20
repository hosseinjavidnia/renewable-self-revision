import RenewableSelfRevision.JointLearning.Caps
import RenewableSelfRevision.JointLearning.Coupling

noncomputable section
namespace RenewableSelfRevision.Inspection
open Filter Set Real Topology MeasureTheory ProbabilityTheory
open RenewableSelfRevision.Learning RenewableSelfRevision.Predictor RenewableSelfRevision.JointLearning
open scoped Classical

/-- T is the total duration outside the protected refill slots.
Use an upper bound L on the number of each kind of paid timed operation. -/
def bill (L : ℕ) (T ρ R k d : ℝ) :=
  L*(1-repair k 1 1) + L*exp (-(ρ*R)) +
    (1-exp (-(ρ*T))) + (1-exp (-(d*(T+L*R)))) + repair k⁻¹ 1 1 + 0.01

def ample (L : ℕ) (T ρ R k d : ℝ) :=
  0.999 < repair k 1 1 ∧ repair k⁻¹ 1 1 < 0.001 ∧
  0.999 < exp (-(2*d)) ∧ bill L T ρ R k d < 0.03

/-- Demanding scarce fuel during exposure and reliable fuel at refill
is consistent even at a single arrival intensity. Fix slots first. -/
theorem finite_budget (L : ℕ) (T : ℝ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧
      ∀ᶠ R : ℝ in atTop, 0 < R ∧
      ∀ᶠ k : ℝ in atTop, 1 < k ∧
      ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d ∧ ample L T ρ R k d := by
  have small (a : ℝ) :
      Tendsto (fun u : ℝ => exp (-(u*a))) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((continuous_exp.comp (show Continuous (fun u : ℝ => -(u*a)) by fun_prop)).continuousAt
      (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,(small T).eventually
    (lt_mem_nhds (by norm_num : (0.999:ℝ) < 1))] with ρ hρ hg
  change 0 < ρ at hρ
  refine ⟨hρ,?_⟩
  have fill : Tendsto (fun R : ℝ => (L:ℝ)*exp (-(ρ*R))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hρ)).const_mul (L:ℝ)
  filter_upwards [eventually_gt_atTop 0,fill.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 0.001))] with R hR hf
  refine ⟨hR,?_⟩
  have fast := repair_large (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) < 1 by norm_num)
  have miss : Tendsto (fun k : ℝ => (L:ℝ)*(1-repair k 1 1)) atTop (𝓝 0) := by
    simpa using (fast.const_sub 1).const_mul (L:ℝ)
  have leak : Tendsto (fun k : ℝ => repair k⁻¹ 1 1) atTop (𝓝 0) := by
    simpa [repair_zero] using repair_tendsto
      (k:=0) (h:=1) (t:=1) tendsto_inv_atTop_zero tendsto_const_nhds tendsto_const_nhds
        (by norm_num)
  filter_upwards [eventually_gt_atTop 1,fast.eventually (lt_mem_nhds (by norm_num : (0.999:ℝ) < 1)),
    miss.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.001)),
    leak.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.001))] with k hk hu hm hl
  refine ⟨hk,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    (small 2).eventually (lt_mem_nhds (by norm_num : (0.999:ℝ) < 1)),
    (small (T+L*R)).eventually (lt_mem_nhds (by norm_num : (0.999:ℝ) < 1))]
    with d hd hd' hx
  refine ⟨hd,hu,hl,by rw [mul_comm];exact hd',?_⟩
  change 0.999 < exp (-(ρ*T)) at hg
  change 0.999 < exp (-(d*(T+L*R))) at hx
  change L*exp (-(ρ*R)) < 0.001 at hf
  change L*(1-repair k 1 1) < 0.001 at hm
  change repair k⁻¹ 1 1 < 0.001 at hl
  unfold bill
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {L : ℕ}

omit [IsProbabilityMeasure μ] in
theorem union_cap {events : Fin L → Set Ω} {r : ℝ} (h : ∀ i, μ.real (events i) ≤ r) :
    μ.real (⋃ i, events i) ≤ L*r := by
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  simp

/-- Potential trials already include the matched terminal catalyst and two repairs.
A missed matched stage on a flip is a timed operation failure. Crossing without
the catalyst cannot itself authorize a change. -/
theorem turnover {T ρ R k d : ℝ} {missed dry : Fin L → Set Ω}
    {stray death errors flip pulse crossed potential : Set Ω}
    (hu : ample L T ρ R k d)
    (ht : Formation.race 50 * Formation.race 5 * repair k 1 1 ≤ μ.real potential)
    (hw : ∀ i, μ.real (missed i) ≤ 1-repair k 1 1)
    (hr : ∀ i, μ.real (dry i) ≤ exp (-(ρ*R)))
    (hs : μ.real stray ≤ 1-exp (-(ρ*T)))
    (hd : μ.real death ≤ 1-exp (-(d*(T+L*R))))
    (he : μ.real errors ≤ 0.01)
    (hf : μ.real (pulse \ flip) ≤ repair k⁻¹ 1 1)
    (ha : flip \ pulse ⊆ ⋃ i, missed i)
    (hc : μ.real (flip \ crossed) ≤ 0.4/2) :
    0.58 < μ.real {ω | ω ∈ potential ∧ ω ∉ ⋃ i, missed i ∧ ω ∉ ⋃ i, dry i ∧
        ω ∉ stray ∧ ω ∉ death ∧ ω ∉ errors ∧ (ω ∈ pulse ∧ ω ∈ crossed ↔ ω ∈ flip)} := by
  let omitted := (⋃ i, missed i) ∪ (⋃ i, dry i) ∪ stray ∪ death ∪ (pulse \ flip) ∪ errors
  have two {A B : Set Ω} {a b : ℝ} (h : μ.real A ≤ a) (j : μ.real B ≤ b) :
      μ.real (A ∪ B) ≤ a+b := (measureReal_union_le ..).trans (add_le_add h j)
  have ho : μ.real omitted ≤ bill L T ρ R k d :=
    two (two (two (two (two (union_cap hw) (union_cap hr)) hs) hd) hf) he
  refine paid_policy hu.1 ht (ho.trans hu.2.2.2.le) hc le_rfl ?_
  intro ω hω
  by_cases a : ω ∈ omitted
  · exact Or.inl (Or.inr a)
  by_cases b : ω ∈ flip \ crossed
  · exact Or.inr b
  simp only [omitted,mem_union,not_or] at a
  refine Or.inl (Or.inl ⟨hω,a.1.1.1.1.1,a.1.1.1.1.2,a.1.1.1.2,a.1.1.2,a.2,?_,?_⟩)
  · exact fun h => Classical.byContradiction fun c => a.1.2 ⟨h.1,c⟩
  · exact fun h => ⟨Classical.byContradiction fun c => a.1.1.1.1.1 (ha ⟨h,c⟩),Classical.byContradiction fun c => b ⟨h,c⟩⟩

end RenewableSelfRevision.Inspection

