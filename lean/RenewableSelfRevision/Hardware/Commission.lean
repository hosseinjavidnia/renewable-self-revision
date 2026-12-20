import RenewableSelfRevision.Hardware.Pulses
import RenewableSelfRevision.Formation.Exposure
import RenewableSelfRevision.Formation.Transfer

open Set Real MeasureTheory ProbabilityTheory Filter Topology RenewableSelfRevision.Formation
open scoped ENNReal Function
noncomputable section
namespace RenewableSelfRevision.Hardware.Lane

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Every realization in the focal event supplies a certificate on the
same region. The assignment need not be constant on the initial event. -/
theorem occurrence {J : Type*} [Fintype J] (D G : Set Ω)
    (F : J → Set Ω) (r : J → ℝ) (c : Limits) (a : Need)
    (hc : D ⊆ ⋃ j, F j)
    (hp : ∀ j, c.Score a (r j)) (ht : ∀ j, r j * μ.real (F j) ≤ μ.real (F j ∩ G))
    (hm : ∀ j, MeasurableSet (F j)) (hg : MeasurableSet G) (hd : Pairwise (Disjoint on F)) :
    c.lower a * μ.real D ≤ μ.real G := by
  apply (mul_le_mul_of_nonneg_left ((measureReal_mono hc).trans
    (measureReal_iUnion_fintype_le _)) (c.pos a).le).trans
  rw [Finset.mul_sum]
  have hs : Pairwise (Disjoint on fun j => F j ∩ G) :=
    fun _ _ h => (hd h).mono inter_subset_left inter_subset_left
  refine (Finset.sum_le_sum (fun j _ => (mul_le_mul_of_nonneg_right
    (c.margin (hp j)) measureReal_nonneg).trans (ht j))).trans ?_
  rw [←measureReal_iUnion_fintype hs (fun j => (hm j).inter hg)]
  exact measureReal_mono (iUnion_subset fun _ => inter_subset_right)

variable {S : Type} [MeasurableSpace S]

/-- Per reached-state and draw certification uses the entire physical
experiment. Each omitted success is charged, even after an apparently
successful early signal. These are potential events on the preassigned
clock law, not lower bounds conditional on a successful report. -/
structure Row (i : Plant) (μ : Measure Ω) (J : Type*) [Fintype J] where
  ideal : Set Ω
  paid : Set Ω
  lost : J → Set Ω
  share : J → ℝ
  start : i.ideal ≤ μ.real ideal
  retain : ideal ⊆ paid ∪ ⋃ j, lost j
  cost : ∀ j, μ.real (lost j) ≤ share j
  total : ∑ j, share j ≤ 0.02

theorem row {J : Type*} [Fintype J] (i : Plant) (r : Row i μ J) :
    i.lower < μ.real r.paid ∧ i.strong < μ.real r.paid :=
  i.conditional r.ideal r.paid r.lost r.share r.retain r.start r.cost r.total

/-- Raw acquisition opportunities until a matched and paid decision.
The support loss covers all common old-duty preparation costs, including
the refill. Invalid initial coverage can be subtracted once. -/
theorem prepare (pending : ℕ → Set Ω) (L : ℕ) (ready init support : Set Ω)
    {η z : ℝ} (hz : z < 0.001) (hη : η < 0.001) (hL : (0.51:ℝ)^L < 0.001)
    (hn : ∀ j, μ.real (pending (j+1)) ≤ 0.51 * μ.real (pending j))
    (hc : univ ⊆ ready ∪ (support ∪ (pending L ∪ init)))
    (hs : μ.real support ≤ z) (hi : μ.real init ≤ η/4) :
    0.995 < μ.real ready := by
  refine lt_of_lt_of_le ?_ (commissioning pending (fun j => μ.real (pending j)/2)
    L ready init support (fun _ => rfl) (fun j => by linarith [hn j]) hc hs hi)
  linarith

/-- Installed K can be the matched instrument or the larger complete
instrument, provided each measured paid event embeds in the indicated
terminal state. No closure of the latter on unmatched paths is used. -/
theorem prescribed {Ξ : Type*} [MeasurableSpace Ξ] {J : Type*} [Fintype J] (i : Plant) (E : Set S) (hE : MeasurableSet E)
    (ν : Measure S) (K : Bool → Kernel S S) (law : Bool → S → Measure Ξ)
    (hμ : ∀ b x, IsProbabilityMeasure (law b x))
    (hrow : ∀ b x, x ∈ E → ∃ r : Row i (law b x) J, law b x r.paid ≤ K b x E)
    (signs : List Bool) :
    ν E * (ENNReal.ofReal i.lower)^signs.length ≤
      RenewableSelfRevision.Renewal.advance (signs.map K) ν E := by
  apply i.prescribed E hE K ν signs
  intro b x hx
  obtain ⟨r,h⟩ := hrow b x hx
  letI := hμ b x
  exact (ENNReal.ofReal_le_ofReal (row i r).1.le).trans
    ((ENNReal.ofReal_toReal_le).trans h)

/-- Combine the constructive local pulse history, installed mass,
and one preassigned sequence of independent fair relative draws.
No conditioning on a future successful return. -/
theorem conjunction {Ξ : Type*} [MeasurableSpace Ξ] {J : Type*} [Fintype J] (i : Plant) (c : Limits)
    (pattern formed : Set Ω) (hc : c.Chain μ pattern twice formed)
    (E : Set S) (hE : MeasurableSet E) (ν : Measure S)
    (ha : ENNReal.ofReal (μ.real formed * 0.995) ≤ ν E)
    (K : Bool → Kernel S S) (law : Bool → S → Measure Ξ)
    (hμ : ∀ b x, IsProbabilityMeasure (law b x))
    (hrow : ∀ b x, x ∈ E → ∃ r : Row i (law b x) J, law b x r.paid ≤ K b x E)
    (signs : List Bool) :
    let k := c.chance twice * 0.995 * (i.lower/2)^signs.length
    0 < k ∧ ENNReal.ofReal (k * μ.real pattern) ≤
      (2⁻¹:ℝ≥0∞)^signs.length * RenewableSelfRevision.Renewal.advance (signs.map K) ν E := by
  intro k
  have hh := c.positive twice
  have hi := (Plant.bounds i).1
  refine ⟨by unfold k; positivity,?_⟩
  have hp := c.path μ hc (Subset.refl formed)
  have he := prescribed i E hE ν K law hμ hrow signs
  have hb := mul_le_mul' ha (le_refl ((ENNReal.ofReal i.lower)^signs.length))
  apply le_trans _ (mul_le_mul' (le_refl _) (hb.trans he))
  calc
    _ ≤ ENNReal.ofReal ((2⁻¹:ℝ)^signs.length*(μ.real formed*0.995*i.lower^signs.length)) := by
      apply ENNReal.ofReal_le_ofReal
      unfold k
      rw [div_eq_mul_inv,mul_pow]
      linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ (2⁻¹:ℝ)^signs.length*0.995*
        i.lower^signs.length by positivity)]
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow hi.le]
      simp


/-- Any law of the actual states after formation, plus kernels on
these states for live commissioning. -/
theorem commission {S : Type} [MeasurableSpace S] (ν : Measure S) (K : Kernel S S)
    (F E : Set S) (hf : MeasurableSet F) (he : MeasurableSet E)
    {p : ℝ} (hp : ENNReal.ofReal p ≤ ν F)
    (h : ∀ s ∈ F, ENNReal.ofReal 0.995 ≤ K s E) :
    ENNReal.ofReal (p*0.995) ≤ (K ∘ₘ ν) E := by
  rw [mul_comm, ENNReal.ofReal_mul (by norm_num)]
  exact (mul_le_mul' le_rfl hp).trans (RenewableSelfRevision.Renewal.one_step_lower ν K hf he h)

theorem locked (i : Plant) : i.locked + 2*0.004 < i.strong ∧
    i.locked < 0.995*i.strong ∧ i.locked < 0.995*i.lower := by
  cases i <;> norm_num [Plant.lower,Plant.strong,Plant.locked]

end RenewableSelfRevision.Hardware.Lane
