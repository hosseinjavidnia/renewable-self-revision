import RenewableSelfRevision.EntranceAudit.Observed
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

open Window
namespace Window
variable {Ω : Type*} {𝓕 : Window Ω} {τ σ : Ω → ℝ≥0∞}
theorem Down.before_end (h : 𝓕.Down τ) (g : 𝓕.Down σ) :
    𝓕.Known τ {w | τ w < σ w} := by
  intro t ht
  letI := 𝓕.F t
  refine (h.qualified (T:=t) g t ht).congr ?_
  ext w
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,h.1,h.2⟩⟩
end Window
namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω) 
variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

variable {d p : ℝ} {x : Y} {A : Set Ω}

omit [PolishSpace Y] [BorelSpace Y] in
theorem persists {w : Ω} {s : ℝ} (hs : 0 ≤ s) (ha : P.Readable d A)
    (h : P.recurrent U A (P.next w s)) : P.recurrent U A w := by
  intro t
  obtain ⟨v,hv,hl,hu,hx⟩ := h t
  rw [P.shift _ _ _ hs hv] at hu
  refine ⟨s+v,add_nonneg hs hv,by linarith,hu,?_⟩
  obtain ⟨M,_,he⟩ := ha
  have hh : (fun i : Icc 0 d => P.Z (P.next w (s+v)) i.val) =
      fun i : Icc 0 d => P.Z (P.next (P.next w s) v) i.val := by
    ext i
    rw [P.shift _ _ _ (add_nonneg hs hv) i.property.1,P.shift _ _ _ hv i.property.1,
      P.shift _ _ _ hs (add_nonneg hv i.property.1),add_assoc]
  rw [he,hh,←he]
  exact hx

theorem entry (hb : IsClosed B) (hd : MeasurableSet D)
    (hu : MeasurableSet U) (ht : 0 ≤ d) (ha : P.Readable d A)
    (hf : (P.view x).Down (P.hit D))
    (hr : ∀ y ∈ B, ∀ᵐ w ∂P.law y, P.recurrent U A w) :
    P.law x (P.goodEnd B D ∩ {w | P.recurrent U A w}) = P.success x B D univ := by
  rw [P.count hb.measurableSet x]
  refine le_antisymm (measure_mono inter_subset_left) ?_
  have h := Window.closed hb (P.adapted x) P.cad
  obtain ⟨hl,hm,hw⟩ := P.markov x (P.hit B) (P.goodEnd B D) h (h.before_end hf)
    (fun _ hw => ne_top_of_lt hw)
  have he : NullMeasurableSet (P.goodEnd B D) (P.law x) :=
    nullMeasurableSet_lt (P.seen hb.measurableSet).aemeasurable (P.seen hd).aemeasurable
  rw [←mul_one (P.law x (P.goodEnd B D))]
  refine restart hl hm hw (P.seen_forever hu ht ha)
    (by rw [Measure.restrict_apply_univ]) ?_ ?_
  · filter_upwards [ae_restrict_mem₀ he] with w h
    have hh := hr _ (reached hb (P.cad w) (ne_top_of_lt h))
    refine le_of_eq ?_
    exact Eq.trans (measure_univ (μ:=P.law (P.Z w (P.hit B w).toReal))).symm
      (measure_congr (hh.mono fun z hy => propext ⟨fun _ => hy,fun _ => mem_univ z⟩))
  exact fun _ h hh => ⟨h,P.persists ENNReal.toReal_nonneg ha hh⟩
end Process
end RenewableSelfRevision.EntranceAudit
