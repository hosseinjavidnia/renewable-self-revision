import RenewableSelfRevision.EntranceAudit.Readable
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

open Window
namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω) 
variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

variable {d p : ℝ} {x : Y} {A E : Set Ω} {τ : Ω → ℝ≥0∞}
omit [PolishSpace Y] [BorelSpace Y] in
theorem trial (hc : (P.view x).compatible (P.law x))
    (h : (P.view x).Down τ) (he : (P.view x).Known τ E)
    (hf : ∀ᵐ w ∂P.law x, τ w ≠ ⊤)
    (ht : ∀ w, τ w ≠ ⊤ → ENNReal.ofReal p ≤ P.law (P.Z w (τ w).toReal) A)
    (ha : MeasurableSet A) :
    P.law x E * ENNReal.ofReal p ≤ P.law x (E ∩ P.observe τ A) := by
  let S := E ∩ {w | τ w ≠ ⊤}
  have hs : (P.view x).Known τ S := he.inter h.finite
  obtain ⟨hl,hm,hw⟩ := P.markov x _ S h hs (fun _ hw => hw.2)
  have hn := hs.seen hc (fun _ hw => hw.2)
  have hh : S =ᵐ[P.law x] E := by
    filter_upwards [hf] with w hw
    exact propext (show w ∈ S ↔ w ∈ E from ⟨fun h => h.1,fun h => ⟨h,hw⟩⟩)
  refine restart hl hm hw ha.nullMeasurableSet
    (by rw [Measure.restrict_apply_univ,measure_congr hh])
    ((ae_restrict_mem₀ hn).mono (fun w h => ht w h.2)) ?_
  exact fun _ h h' => ⟨h.1,h.2,h'⟩

theorem contraction (hc : (P.view x).compatible (P.law x))
    (h : (P.view x).Down τ) (he : (P.view x).Known τ E)
    (hf : ∀ᵐ w ∂P.law x, τ w ≠ ⊤) (hp : 0 ≤ p)
    (ht : ∀ w, τ w ≠ ⊤ → ENNReal.ofReal p ≤ P.law (P.Z w (τ w).toReal) A)
    (ha : P.Readable d A) :
    (P.law x).real (E ∩ (P.observe τ A)ᶜ) ≤ (P.law x).real E * (1-p) := by
  have hm := P.trial hc h he hf ht ha.measurable
  have hw := (he.later (h.plus_time d) (fun w => le_self_add)).inter (read_after ha h)
  have hn := hw.seen hc (by
    intro w h
    exact ENNReal.add_ne_top.mpr ⟨h.2.1,ENNReal.ofReal_ne_top⟩)
  have hu := ENNReal.toReal_mono (measure_ne_top _ _) hm
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp] at hu
  have heq : E ∩ (P.observe τ A)ᶜ = E \ (E ∩ P.observe τ A) := by
    ext w
    simp only [mem_inter_iff, mem_compl_iff,mem_diff]
    tauto
  rw [heq,measureReal_def,measureReal_def,
    measure_diff inter_subset_left hn (measure_ne_top _ _),
    ENNReal.toReal_sub_of_le (measure_mono inter_subset_left)]
  linarith
  exact measure_ne_top _ _

def quiet (U : Set Y) (d : ℝ) (A : Set Ω) (j : ℕ) : ℕ → Set Ω
  | 0 => univ
  | n+1 => quiet U d A j n ∩ (P.observe (sequence P.Z U d (j+n)) A)ᶜ

theorem earlier (x : Y) (hu : IsClosed U) (hd : 0 ≤ d)
    (ha : P.Readable d A) (j n : ℕ) :
    (P.view x).Known (sequence P.Z U d (j+n)) (P.quiet U d A j n) := by
  induction n with
  | zero => exact (P.all_down hu x d j).univ
  | succ n ih =>
    have hh := P.all_down hu x d (j+n)
    have hl := hh.plus_time d
    have hs := (ih.later hl (fun w => le_self_add)).inter ((read_after ha hh).compl hl)
    rw [quiet,←Nat.add_assoc]
    exact hs.later (P.all_down hu x d _)
      (fun w => (add_le_add_left (ENNReal.ofReal_le_ofReal (by linarith : d ≤ 2*d)) _).trans
        (P.ordered hu (j+n) w))

end Process
end RenewableSelfRevision.EntranceAudit
