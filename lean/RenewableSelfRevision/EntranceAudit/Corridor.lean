import RenewableSelfRevision.EntranceAudit.Process
noncomputable section
namespace RenewableSelfRevision.EntranceAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

theorem below {a b c : ℝ≥0∞} (h : ∀ d < a, d*b ≤ c) : a*b ≤ c := by
  have he : a = ⨆ d : Iio a, d.val := le_antisymm
    (le_of_forall_lt_imp_le_of_dense fun d hd =>
      le_iSup (fun t : Iio a => t.val) ⟨d,hd⟩) (iSup_le fun d => d.property.le)
  rw [he,ENNReal.iSup_mul]
  exact iSup_le fun d => h _ d.property

namespace Process
variable {Y Ω : Type*} [MetricSpace Y] [MeasurableSpace Y] [MeasurableSpace Ω]
    (P : Process Y Ω)
variable [PolishSpace Y] [BorelSpace Y] {B D U : Set Y}

theorem stage {T u : ℝ} (hb : IsClosed B) (hd : MeasurableSet D)
    (hu : MeasurableSet U) (x : Y) (hD : (P.view x).Down (P.hit D))
    (hT : 0 ≤ T) (ht : 0 ≤ u) {a b : ℝ≥0∞}
    (ha : a ≤ P.law x (P.step B D U T))
    (hg : ∀ y ∈ U, b ≤ P.law y (P.result B D u)) :
    a * b ≤ P.law x (P.result B D (T+u)) := by
  refine deadline hb.measurableSet (P.seen hd) P.state P.cad (fun t h => ?_)
  refine below fun d hda => ?_
  obtain ⟨C,hc,hk,hb'⟩ := inner hu (P.pair hb.measurableSet hd)
    P.state P.cad hT (show T < t-u by linarith) (hda.trans_le ha)
  have he := P.bound hb hd hk x hD (show 0 ≤ t-u by linarith) ht hb' (fun y hy => hg y (hc hy))
  rwa [sub_add_cancel] at he

/-- Each constructor stores the one-stage hypotheses only. -/
inductive Route (P : Process Y Ω) (B D : Set Y) :
    Set Y → List ℝ → List ℝ≥0∞ → Prop where
  | finish {U : Set Y} {t : ℝ} {a : ℝ≥0∞} (ht : 0 ≤ t) (ha : 0 < a)
      (h : ∀ x ∈ U, a ≤ P.law x (P.result B D t)) : Route P B D U [t] [a]
  | next {U V : Set Y} {t : ℝ} {a : ℝ≥0∞} {s : List ℝ} {q : List ℝ≥0∞}
      (hv : MeasurableSet V) (ht : 0 ≤ t) (ha : 0 < a)
      (h : ∀ x ∈ U, a ≤ P.law x (P.step B D V t))
      (rest : Route P B D V s q) : Route P B D U (t::s) (a::q)

theorem corridor (hb : IsClosed B) (hd : MeasurableSet D)
    (hD : ∀ x, (P.view x).Down (P.hit D)) {s : List ℝ} {q : List ℝ≥0∞}
    (h : P.Route B D U s q) :
    0 ≤ s.sum ∧ 0 < q.prod ∧ ∀ x ∈ U, q.prod ≤ P.law x (P.result B D s.sum) := by
  induction h with
  | finish ht ha h => simpa using And.intro ht (And.intro ha h)
  | next hv ht ha h _ ih =>
    rw [List.sum_cons, List.prod_cons]
    exact ⟨add_nonneg ht ih.1,ENNReal.mul_pos ha.ne' ih.2.1.ne',
      fun x hx => P.stage hb hd hv x (hD x) ht ih.1 (h x hx) ih.2.2⟩

theorem usual (hb : IsClosed B) (hd : MeasurableSet D)
    (hf : ∀ x, (P.view x).Usual) {s : List ℝ} {q : List ℝ≥0∞}
    (h : P.Route B D U s q) {x : Y} (hx : x ∈ U) :
    0 < q.prod ∧ q.prod ≤ P.law x (P.result B D s.sum) := by
  have hm := P.corridor hb hd (fun y => Window.debut (hf y) hd (P.adapted y) P.cad) h
  exact ⟨hm.2.1,hm.2.2 x hx⟩

end Process
end RenewableSelfRevision.EntranceAudit
