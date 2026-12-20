import RenewableSelfRevision.EntranceAudit.Delay
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

open Window
variable {Ω Y : Type*} {τ : Ω → ℝ≥0∞} {Z : Ω → ℝ → Y} {C : Set Y}

def light (r : ℝ≥0∞) (t : ℝ) : ℝ := if r ≤ ENNReal.ofReal t then 1 else 0

def again (Z : Ω → ℝ → Y) (C : Set Y) (τ : Ω → ℝ≥0∞) (w : Ω) :=
  first (fun t => (Z w t,light (τ w) t)) (C ×ˢ {(1:ℝ)})

theorem lamp (r : ℝ≥0∞) (t : ℝ) : ContinuousWithinAt (light r) (Ici t) t := by
  by_cases h : r ≤ ENNReal.ofReal t
  · refine (continuousWithinAt_const (b:=(1:ℝ))).congr_of_eventuallyEq ?_ (if_pos h)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact if_pos (h.trans (ENNReal.ofReal_le_ofReal hx))
  refine (continuousWithinAt_const (b:=(0:ℝ))).congr_of_eventuallyEq ?_ (if_neg h)
  have he := (ENNReal.continuous_ofReal.continuousWithinAt (x:=t) (s:=Ici t)).tendsto
  filter_upwards [he.eventually (eventually_lt_nhds (not_le.mp h))] with x hx
  exact if_neg hx.not_ge

theorem reached_again [TopologicalSpace Y] (hc : IsClosed C)
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t)
    {w : Ω} (hf : again Z C τ w ≠ ⊤) :
    Z w (again Z C τ w).toReal ∈ C ∧ τ w ≤ again Z C τ w := by
  have hh := reached (hc.prod (isClosed_singleton (x:=(1:ℝ))))
    (fun t ht => (hz w t ht).prodMk (lamp (τ w) t)) hf
  have hl : light (τ w) (again Z C τ w).toReal = 1 := hh.2
  simp [light,ENNReal.ofReal_toReal hf] at hl
  exact ⟨hh.1,hl⟩

theorem again_down [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {𝓕 : Window Ω} (hc : IsClosed C) (hm : 𝓕.Adapted Z)
    (hz : ∀ w t, 0 ≤ t → ContinuousWithinAt (Z w) (Ici t) t)
    (hs : 𝓕.Down τ) : 𝓕.Down (again Z C τ) := by
  refine Window.closed (hc.prod (isClosed_singleton (x:=(1:ℝ))))
    (Z:=fun w t => (Z w t,light (τ w) t)) ?_
    (fun w t ht => (hz w t ht).prodMk (lamp (τ w) t))
  intro t ht
  letI := 𝓕.F t
  exact (hm t ht).prodMk (Measurable.ite (hs t ht) measurable_const measurable_const)

def Returns (Z : Ω → ℝ → Y) (C : Set Y) (w : Ω) := ∀ t : ℝ, 0 ≤ t → ∃ s ≥ t, Z w s ∈ C

theorem again_finite {w : Ω} (hr : Returns Z C w) (ht : τ w ≠ ⊤) :
    again Z C τ w ≠ ⊤ := by
  obtain ⟨s,hs,hc⟩ := hr (τ w).toReal ENNReal.toReal_nonneg
  have hu := ENNReal.toReal_nonneg.trans hs
  have he : light (τ w) s = 1 :=
    if_pos ((ENNReal.le_ofReal_iff_toReal_le ht hu).mpr hs)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (before hu ⟨hc,he⟩)

def sequence (Z : Ω → ℝ → Y) (C : Set Y) (d : ℝ) : ℕ → Ω → ℝ≥0∞
  | 0 => fun w => first (Z w) C
  | n+1 => again Z C (plus (sequence Z C d n) (2*d))

theorem all_finite {w : Ω} (hr : Returns Z C w) (d : ℝ) (n : ℕ) :
    sequence Z C d n w ≠ ⊤ := by
  induction n with
  | zero =>
    obtain ⟨t,ht,hc⟩ := hr 0 le_rfl
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (before ht hc)
  | succ n ih => exact again_finite hr (ENNReal.add_ne_top.mpr ⟨ih,ENNReal.ofReal_ne_top⟩)
end RenewableSelfRevision.EntranceAudit
