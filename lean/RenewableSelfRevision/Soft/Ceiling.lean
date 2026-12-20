import RenewableSelfRevision.Soft.Law
import RenewableSelfRevision.Service.Ceiling

noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real Coefficient Joint Upper MeasureTheory Service
variable {S A X ι E : Type*} [Fintype A] [Fintype S] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (g : E →L[ℝ] ℝ)
  {T p : ℝ} {e : ℝ → ℝ}

theorem ceiling (hy : Q.center o (Q.row Y) = 0) (hT : 0 < T)
    (hp : 0 ≤ p) (hp' : p < 1)
    (he : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    {m : ℝ} (hm :
      (∫ w in strictEvent (ContinuousLinearMap.pi ℓ) T, Wiener.terminalWeight hT.le g w
        ∂Wiener.window (Q.driver o (Q.correct o Y)) T) < m) (K : ℝ) :
    ∀ᶠ B in atTop, ∀ (R : Rule S A X) (x : X → ι → ℝ),
      Rules Q R (box ι) ((1+e B)*B) K (lines ℓ Y) (marks g Y) x →
      ∀ i z v, valid Q R p B⁻¹ (horizon T B) i z v → v < m := by
  apply block Q o Y ℓ g hy hT box_geometry hp hp' he hn _ K
  let L := Q.driver o (Q.correct o Y)
  let W := ContinuousLinearMap.pi ℓ
  have heq := (measureReal_eq_measureReal_iff (measure_ne_top (Wiener.window L T) _)
    (measure_ne_top _ _)).mp (no_ceiling_mass W L hT.le)
  have he' := ae_eq_of_subset_of_measure_ge (strict_sub W) heq.ge
    (strict_measurable W T).nullMeasurableSet (measure_ne_top _ _)
  rw [setIntegral_congr_set he'] at hm
  exact hm

end RenewableSelfRevision.Soft
