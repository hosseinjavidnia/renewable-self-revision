import RenewableSelfRevision.Probe.Squeeze

noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set Markov Markov.Law Reserve
open scoped Classical
variable {ι S A E : Type*} [Fintype A] [Fintype S] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T : ℝ} {x : ι → ℝ}

def uniform (r : (ι → ℝ) → ℝ) (f : ℝ → (ι → ℝ) → S → ℝ) :=
  ∀ ε > (0:ℝ), ∀ᶠ B in atTop, ∀ i x, x ∈ box ι → |f B x i - r x| < ε

theorem uniform_limit (he : ∀ j i a, net (L j) i a = ℓ j (Y i a))
    (hT : 0 < T) (hy : Q.center o (Q.row Y) = 0)
    (hv : fluctuates ℓ (Q.driver o (Q.correct o Y))) :
    uniform (response ℓ (Q.driver o (Q.correct o Y)) T) (trial Q L T) := by
  intro ε hp
  let D := Q.driver o (Q.correct o Y)
  let r := response ℓ D T
  have hh : 0 < ε/2 := by positivity
  have hc : ContinuousOn r (box ι) := response_continuous ℓ D hv hT
  have hl (x : ι → ℝ) (hx : x ∈ box ι) :
      ∃ δ > 0, ∀ᶠ B in atTop, ∀ i y, y ∈ box ι → dist y x < δ → |trial Q L T B y i-r y| < ε := by
    obtain ⟨δ,hδ,h⟩ := local_limit Q o Y L ℓ he hT hy hv hx hh
    obtain ⟨d,hd,hd'⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) _ hh
    refine ⟨min δ d,lt_min hδ hd,?_⟩
    filter_upwards [h] with B hb i y hy hclose
    have hu := hd' hy (lt_min_iff.mp hclose).2
    have hh' := hb i y hy (by rw [← dist_eq_norm]; exact (lt_min_iff.mp hclose).1)
    rw [Real.dist_eq] at hu
    change |trial Q L T B y i-r x| < ε/2 at hh'
    rw [abs_lt] at *
    constructor <;> linarith
  choose! δ hd hh' using hl
  obtain ⟨s,hs,hs'⟩ := box_geometry.compact.elim_nhds_subcover (fun x => Metric.ball x (δ x))
    (fun x hx => Metric.ball_mem_nhds x (hd x hx))
  filter_upwards [((eventually_all_finite s.finite_toSet).mpr
    (fun x hx => hh' x (hs x hx)))] with B hb i y hy
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hs' hy)
  obtain ⟨h,h'⟩ := mem_iUnion.mp hx
  exact hb x h i y hy h'

end RenewableSelfRevision.Probe
