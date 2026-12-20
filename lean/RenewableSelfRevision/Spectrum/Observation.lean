import RenewableSelfRevision.Spectrum.Minimizing
import RenewableSelfRevision.TraceWalk.Conditional

/-! Conditional measurement from the diffusion, using a truly uniform
initial stock. The strip width is held fixed until after the time limit. -/
noncomputable section
namespace RenewableSelfRevision.Spectrum
open Set Filter Topology MeasureTheory Energy TraceWalk TraceOperator Markov Markov.Law
open scoped RealInnerProductSpace Classical

variable {ι S A E : Type*} [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (m : ι → ℝ)
  {G : Set (ι → ℝ)} {γ t a : ℝ} (h : Trace.Independent Q o Y ℓ) (hg : Joint.Geometry G γ)

local notation "v" => Trace.variance Q o Y ℓ
local notation "D" => res Q o Y ℓ

variable (i : ι) {ε : ℝ} {g : Trial G}

omit [MeasurableSpace E] [BorelSpace E] in
theorem ratio_eq (hG : MeasurableSet G) (hu : Half Q o Y ℓ t g) (ε : ℝ) :
    ratio D G t i ε = ‖mask (wall_meas i ε) g.amp‖^2 := by
  obtain ⟨f,hf,_,he⟩ := hu
  have hh : ⇑f =ᵐ[volume] G.indicator (reach D G t) := by
    refine hf.trans (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ G
    · simp [shape,hx,TraceOperator.weight,TraceWalk.tilted_zero,TraceWalk.reach]
    · simp [shape,hx]
  have h1 : ‖f‖^2 = ∫ x in G, reach D G t x ^2 := by
    rw [Energy.norm_sq,← integral_indicator hG]
    apply integral_congr_ae
    filter_upwards [hh] with x hx
    by_cases h : x ∈ G <;> simp [hx,h]
  have h2 : ‖mask (wall_meas i ε) f‖^2 = ∫ x in G ∩ band i ε, reach D G t x ^2 := by
    rw [Energy.norm_sq,← integral_indicator (hG.inter (band_meas i ε))]
    apply integral_congr_ae
    filter_upwards [hh,mask_ae (wall_meas i ε) f] with x hx hy
    by_cases h : x ∈ G <;> by_cases hw : x i < ε <;> simp [hy,wall,band,h,hw,hx]
  rw [ratio,he,unitize,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (inv_nonneg.mpr (norm_nonneg _)),mul_pow,inv_pow,h1,h2,div_eq_inv_mul]

def midpointReading (G : Set (ι → ℝ)) (i : ι) (ε t : ℝ) :=
  if ht : 0 < t then observed D G ht i ε else 0

include hg h
theorem reading_limit
    (hu : ∀ f : Trial G, (∀ j : Trial G, cost v f ≤ cost v j) → f.amp = g.amp)
    (he : 0 < ε) :
    Tendsto (midpointReading Q o Y ℓ G i ε) atTop (𝓝 (∫ x in wall i ε, g.amp x ^ 2)) := by
  obtain ⟨U,hU⟩ := half_exists Q o Y ℓ h hg
  have hs := half_amp Q o Y ℓ h hg hU hu
  rw [← mask_sq (wall_meas i ε)]
  refine (((mask (wall_meas i ε)).continuous.continuousAt.tendsto.comp hs).norm.pow 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  rw [midpointReading,dif_pos ht,observed_eq D v hg h.1 (resource_diagonal Q o Y ℓ h) ht i he,
    ratio_eq Q o Y ℓ i hg.compact.measurableSet (hU t ht)]
  rfl

theorem observation
    (hu : ∀ f : Trial G, (∀ j : Trial G, cost v f ≤ cost v j) → f.amp = g.amp) :
    Tendsto (fun ε => limUnder atTop (midpointReading Q o Y ℓ G i ε)/ε)
      (𝓝[>] (0:ℝ)) (𝓝 (surface g i)) := by
  refine (trace_observed (fun x hx => hg.nn x hx : G ⊆ quadrant ι) g i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [(reading_limit Q o Y ℓ h hg i hu he).limUnder_eq]

end RenewableSelfRevision.Spectrum
