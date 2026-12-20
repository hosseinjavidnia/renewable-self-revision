import RenewableSelfRevision.EntranceAudit.Active
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω) 
variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

variable {f g : Y → ℝ} {M l : ℝ}

def held (B D : Set Y) (f : Y → ℝ) (t : ℝ) (w : Ω) :=
  f (P.Z w (min (ENNReal.ofReal t) (P.endTime B D w)).toReal)

def clears (B D : Set Y) (f : Y → ℝ) (w : Ω) :=
  P.hit D w ≠ ⊤ → P.hit D w ≤ P.hit B w → f (P.Z w (P.hit D w).toReal) = 0

omit [PolishSpace Y] [BorelSpace Y] in
theorem clears_closed (hd : IsClosed D) (h : ∀ y ∈ D, f y = 0) (w : Ω) : P.clears B D f w :=
  fun hf _ => h _ (reached hd (P.cad w) hf)

omit [PolishSpace Y] [BorelSpace Y] in
theorem clears_continuous (h : ∀ y ∈ D, f y = 0) (w : Ω)
    (hc : ∀ t, 0 ≤ t → ContinuousWithinAt (fun s => f (P.Z w s)) (Ici t) t) :
    P.clears B D f w := by
  intro hf _
  have hx := (finite_time hf).1
  have hh := attained hc (isClosed_singleton (x:=(0:ℝ))) _ hx
    (fun s hs => ⟨hs.1,h _ hs.2⟩)
  rw [hit,(finite_time hf).2]
  exact hh.2.1

omit [PolishSpace Y] [BorelSpace Y] in
theorem split (hb : IsClosed B) (h : ∀ y ∈ B, f y = 1)
    {w : Ω} (hd : P.clears B D f w) {t : ℝ} (ht : 0 ≤ t) :
    P.held B D f t w = P.untilExit B D f t w + (P.result B D t).indicator (1 : Ω → ℝ) w := by
  simp only [held,untilExit,indicator,mem_setOf_eq,result,wins,max_eq_left ht]
  by_cases he : ENNReal.ofReal t < P.endTime B D w
  · have hh := (lt_min_iff.mp he).1
    rw [min_eq_left he.le,ENNReal.toReal_ofReal ht,if_pos he,if_neg (fun h => hh.not_ge h.1),
      add_zero]
  have hu := le_of_not_gt he
  rw [min_eq_right hu,if_neg he,zero_add]
  by_cases hs : P.hit B w < P.hit D w
  · rw [endTime,min_eq_left hs.le] at hu ⊢
    rw [if_pos ⟨hu,hs⟩]
    exact h _ (reached hb (P.cad w) (ne_top_of_lt hs))
  rw [endTime,min_eq_right (not_lt.mp hs)] at hu ⊢
  rw [if_neg (fun hp => hs hp.2)]
  exact hd (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu) (not_lt.mp hs)

theorem decompose (hb : IsClosed B) (hd : MeasurableSet D)
    (hf : Measurable f) (hm : 0 ≤ M) (h : ∀ y, ‖f y‖ ≤ M)
    (hB : ∀ y ∈ B, f y = 1) {x : Y} (hD : ∀ᵐ w ∂P.law x, P.clears B D f w)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ w, P.held B D f t w ∂P.law x) =
      P.mean x B D f t + (P.success x B D).real (Iic t) := by
  have hs : NullMeasurableSet (P.result B D t) (P.law x) :=
    win_seen hb.measurableSet (P.seen hd) P.state P.cad
  obtain ⟨S,_,hS,he⟩ := hs.exists_measurable_superset_ae_eq
  have hh := indicator_ae_eq_of_ae_eq_set (f:=(1:Ω → ℝ)) he
  have hv : P.held B D f t =ᵐ[P.law x] fun w =>
      P.untilExit B D f t w + S.indicator (1:Ω → ℝ) w := by
    filter_upwards [hD,hh] with w hw heq
    exact (P.split hb hB hw ht).trans (congrArg (_+·) heq.symm)
  have hint : Integrable (S.indicator (1:Ω → ℝ)) (P.law x) :=
    (integrable_const (1:ℝ)).indicator hS
  rw [integral_congr_ae hv, integral_add (P.active hb.measurableSet hd hf hm h x t)
    hint,integral_indicator_one hS,
    measureReal_congr he,measureReal_def,measureReal_def,P.cdf hb.measurableSet x ht]
  rfl

end Process
end RenewableSelfRevision.EntranceAudit
