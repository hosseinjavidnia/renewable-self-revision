import RenewableSelfRevision.Spill.Quadratic
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real Coefficient LogConcave
open scoped NNReal Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T γ : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable (hd : Joint.Geometry G γ) (ht : 0 < T)

def finiteMean (g : E →L[ℝ] ℝ) (t : ℝ) :=
  if ht : 0 < t then response X G L ht g else 0

def bias (g : E →L[ℝ] ℝ) := limUnder atTop (finiteMean X G L g)

include hd in
omit [DecidableEq ι] in
theorem pressure (g : E →L[ℝ] ℝ) : Tendsto (fun t => rate X G L t g)
    atTop (𝓝 (Upper.fullPressure X G L g)) :=
  Upper.full_limit X G L g hd.down hd.nn hd.compact.isClosed hd.pos hd.box

include hd in
theorem secant (g : E →L[ℝ] ℝ) {u : ℝ} (hu : 0 < u) {t : ℝ} (ht : 0 < t) :
    let a := (rate X G L t (u • g) - rate X G L t 0)/u
    finiteMean X G L g t ≤ a ∧ a ≤ finiteMean X G L g t + u*quadratic L g := by
  intro a
  obtain ⟨hl,hh⟩ := And.intro (supporting X G L hd ht (u • g))
    (majorant X G L hd ht (u • g))
  rw [rescale] at hl
  rw [rescale,scale] at hh
  unfold a finiteMean
  rw [dif_pos ht,le_div_iff₀ hu,div_le_iff₀ hu]
  constructor <;>linarith

include hd in
theorem average (g : E →L[ℝ] ℝ) :
    Tendsto (finiteMean X G L g) atTop (𝓝 (bias X G L g)) := by
  suffices hh : Cauchy (atTop.map (finiteMean X G L g)) by
    obtain ⟨m,hm⟩ := cauchy_map_iff_exists_tendsto.mp hh
    rwa [bias,hm.limUnder_eq]
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro δ hδ
  have he : Tendsto (fun u : ℝ => u*quadratic L g) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).mul_const
      (quadratic L g)
  obtain ⟨u,hu,hu'⟩ := ((he.eventually (gt_mem_nhds (show (0:ℝ) < δ/3 by positivity))).and
    (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioi 0)).exists
  have hp := ((pressure X G L hd (u • g)).sub (pressure X G L hd 0)).div_const u
  let c := (Upper.fullPressure X G L (u • g)-Upper.fullPressure X G L 0)/u
  refine ⟨Ioo (c-2*δ/3) (c+δ/3),?_,?_⟩
  · rw [Filter.mem_map]
    filter_upwards [Metric.tendsto_nhds.mp hp (δ/3) (by positivity),
        eventually_gt_atTop (0:ℝ)] with t h ht
    rw [Real.dist_eq,abs_lt] at h
    obtain ⟨hl,hh⟩ := secant X G L hd g (show 0 < u from hu') ht
    change u*quadratic L g < δ/3 at hu
    change c-2*δ/3 < finiteMean X G L g t ∧ finiteMean X G L g t < c+δ/3
    unfold c
    constructor <;> linarith [h.1,h.2]
  rintro x ⟨hx,hy⟩ y ⟨hl,hh⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;>linarith

include hd in
theorem envelope (g : E →L[ℝ] ℝ) :
    Upper.fullPressure X G L g - Upper.fullPressure X G L 0 ∈
      Icc (bias X G L g) (bias X G L g + quadratic L g) := by
  have hp := (pressure X G L hd g).sub (pressure X G L hd 0)
  have he := average X G L hd g
  constructor
  · refine le_of_tendsto_of_tendsto he hp ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simpa [finiteMean,ht] using supporting X G L hd ht g
  refine le_of_tendsto_of_tendsto hp (he.add_const _) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  simpa [finiteMean,ht] using majorant X G L hd ht g

end RenewableSelfRevision.Spill
