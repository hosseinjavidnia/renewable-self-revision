import RenewableSelfRevision.EntranceAudit.Identity
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω) 
variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

theorem path : Measurable (fun z : ℝ × Ω => P.Z z.2 (max z.1 0)) := by
  let L : ℕ × Ω → Record Y := fun p => encode (P.Z p.2) p.1
  have hm : Measurable L := by
    refine measurable_from_prod_countable_right (fun k => ?_)
    exact (saved (T:=k) (Z:=P.Z) (Nat.cast_nonneg _) (fun t ht => P.state _ ht.1)
      (D:=fun _ => 0) measurable_const).fst
  have ht : Measurable (fun z : ℝ × Ω => max z.1 0) := measurable_fst.max measurable_const
  have hh := decoded.comp ((hm.comp
    ((Nat.measurable_ceil.comp ht).prodMk measurable_snd)).prodMk ht)
  convert hh using 1
  ext z
  exact (right ⟨le_max_right _ _,Nat.le_ceil _⟩
    (P.cad z.2 (max z.1 0) (le_max_right _ _))).symm

def endTime (B D : Set Y) (w : Ω) := min (P.hit B w) (P.hit D w)
def untilExit (B D : Set Y) (f : Y → ℝ) (t : ℝ) :=
  {w | ENNReal.ofReal t < P.endTime B D w}.indicator (fun w => f (P.Z w (max t 0)))
def mean (x : Y) (B D : Set Y) (f : Y → ℝ) (t : ℝ) :=
  ∫ w, P.untilExit B D f t w ∂P.law x

variable {f : Y → ℝ} {M : ℝ}

theorem seen_mean (hb : MeasurableSet B) (hd : MeasurableSet D)
    (hf : Measurable f) (x : Y) : Measurable (P.mean x B D f) := by
  have he : AEMeasurable (P.endTime B D) (P.law x) := (P.pair hb hd).aemeasurable
  let A := {z : ℝ × Ω | ENNReal.ofReal z.1 < he.mk _ z.2}
  have hh : MeasurableSet A := measurableSet_lt
    (ENNReal.measurable_ofReal.comp measurable_fst) (he.measurable_mk.comp measurable_snd)
  have hg := ((hf.comp P.path).indicator hh).stronglyMeasurable.integral_prod_right'
    (ν:=P.law x) |>.measurable
  convert hg using 1
  ext t
  apply integral_congr_ae
  filter_upwards [he.ae_eq_mk] with w hw
  change P.endTime B D w = _ at hw
  simp only [untilExit,A,indicator,mem_setOf_eq,Function.comp_apply,hw]

omit [PolishSpace Y] [BorelSpace Y] in
theorem bounded (hm : 0 ≤ M) (h : ∀ y, ‖f y‖ ≤ M) (t : ℝ) (w : Ω) :
    ‖P.untilExit B D f t w‖ ≤ M := by
  unfold untilExit indicator
  split
  · exact h _
  simpa using hm

omit [PolishSpace Y] [BorelSpace Y] in
theorem bounded_mean (hm : 0 ≤ M) (h : ∀ y, ‖f y‖ ≤ M) (x : Y) (t : ℝ) :
    ‖P.mean x B D f t‖ ≤ M := by
  simpa [mean] using norm_integral_le_of_norm_le_const (μ:=P.law x)
    (Eventually.of_forall (P.bounded (B:=B) (D:=D) hm h t))

theorem active (hb : MeasurableSet B) (hd : MeasurableSet D)
    (hf : Measurable f) (hm : 0 ≤ M) (h : ∀ y, ‖f y‖ ≤ M) (x : Y) (t : ℝ) :
    Integrable (P.untilExit B D f t) (P.law x) :=
  (integrable_const M).mono' (((hf.comp (P.state _ (le_max_right t 0))).aemeasurable.indicator₀
     (nullMeasurableSet_lt aemeasurable_const (P.pair hb hd).aemeasurable)).aestronglyMeasurable)
     (Eventually.of_forall (P.bounded hm h t))

end Process
end RenewableSelfRevision.EntranceAudit
