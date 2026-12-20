import RenewableSelfRevision.EntranceAudit.Window
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

/-- Path laws on a common realization. The completed filtration may depend
on the initial state. The identity below is the strong Markov property for
a past event on which the stopping time is finite. -/
structure Process (Y Ω : Type*) [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω] where
  Z : Ω → ℝ → Y
  law : Y → Measure Ω
  next : Ω → ℝ → Ω
  view : Y → Window Ω
  prob : ∀ x, IsProbabilityMeasure (law x)
  state : ∀ t, 0 ≤ t → Measurable (fun w => Z w t)
  adapted : ∀ x, (view x).Adapted Z
  cad : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t
  shift : ∀ w s t, 0 ≤ s → 0 ≤ t → Z (next w s) t = Z w (s+t)
  markov : ∀ x τ A, (view x).Down τ → (view x).Known τ A → (∀ w ∈ A, τ w ≠ ⊤) →
    AEMeasurable (fun w => law (Z w (τ w).toReal)) ((law x).restrict A) ∧
    AEMeasurable (fun w => next w (τ w).toReal) ((law x).restrict A) ∧
    ((law x).restrict A).map (fun w => next w (τ w).toReal) =
      ((law x).restrict A).bind (fun w => law (Z w (τ w).toReal))

namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω)

def hit (B : Set Y) (w : Ω) := first (P.Z w) B

def result (B D : Set Y) (T : ℝ) := wins T P.Z (P.hit D) B

def step (B D U : Set Y) (T : ℝ) :=
  wins T P.Z (fun w => min (P.hit B w) (P.hit D w)) U

attribute [instance] prob

variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

theorem seen {μ : Measure Ω} [IsFiniteMeasure μ] (h : MeasurableSet B) :
    NullMeasurable (P.hit B) μ :=
  measurable_first h P.state P.cad

theorem pair {μ : Measure Ω} [IsFiniteMeasure μ] (hb : MeasurableSet B) (hd : MeasurableSet D) :
    NullMeasurable (fun w => min (P.hit B w) (P.hit D w)) μ := by
  have hh : Measurable (fun w : NullMeasurableSpace Ω μ => min (P.hit B w) (P.hit D w)) :=
    (P.seen hb).measurable'.min (P.seen hd).measurable'
  exact hh

theorem bound {T u : ℝ} (hb : IsClosed B) (hd : MeasurableSet D)
    (hu : IsCompact U) (x : Y) (hD : (P.view x).Down (P.hit D))
    (hT : 0 ≤ T) (ht : 0 ≤ u) {a b : ℝ≥0∞}
    (ha : a ≤ P.law x (P.step B D U T))
    (hg : ∀ y ∈ U, b ≤ P.law y (P.result B D u)) :
    a * b ≤ P.law x (P.result B D (T+u)) := by
  let A := P.step B D U T
  have hs : (P.view x).Down (P.hit U) := Window.closed hu.isClosed (P.adapted x) P.cad
  have he : (P.view x).Down (P.hit B) := Window.closed hb (P.adapted x) P.cad
  have hf (w) (h : w ∈ A) : P.hit U w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h.1
  obtain ⟨hl,hm,hw⟩ := P.markov x (P.hit U) A hs (hs.qualified (he.earlier hD)) hf
  have hn : NullMeasurableSet A (P.law x) :=
    win_seen hu.measurableSet (P.pair hb.measurableSet hd) P.state P.cad
  refine restart (W:=P.result B D u) hl hm hw
    (win_seen hb.measurableSet (P.seen hd) P.state P.cad)
    (by rwa [Measure.restrict_apply_univ]) ?_ ?_
  · filter_upwards [ae_restrict_mem₀ hn] with w h
    exact hg _ (reached hu.isClosed (P.cad w) (hf w h))
  intro w h hh
  have hs' := (ENNReal.le_ofReal_iff_toReal_le (hf w h) hT).mp h.1
  have hd' := (lt_min_iff.mp h.2).2
  exact shift_goal ENNReal.toReal_nonneg hs' ht hb (P.cad _)
    (by rw [ENNReal.ofReal_toReal (hf w h)];exact hd') (P.shift w _ · ENNReal.toReal_nonneg)
    hh.1 hh.2

end Process
end RenewableSelfRevision.EntranceAudit
