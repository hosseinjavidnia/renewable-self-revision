import RenewableSelfRevision.GraphAudit.Small
import RenewableSelfRevision.WitnessAudit.Edges
noncomputable section
namespace RenewableSelfRevision.GraphAudit
open Finset HistoricalFormation
open scoped Classical
variable {S : Type} [Fintype S] {R : S → S → Prop} {s r : S} {k : Rates} {E : ℕ}

open MeasureTheory WitnessAudit.Graph
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℝ} {M : Ω → S → S → Prop}

omit [Fintype S] in
theorem atom [Countable S] (h : Edges M μ p) (L : S → S → Prop) :
    MeasurableSet {w | M w = L} := by
  have he : {w | M w = L} = ⋂ i, ⋂ j, {w | M w i j ↔ L i j} := by
    ext w
    simp only [Set.mem_setOf,Set.mem_iInter,funext_iff,eq_iff_iff]
  rw [he]
  refine .iInter fun i => .iInter fun j => ?_
  by_cases hh : L i j
  · have hm := (h.meas (i,j)).compl
    simpa [absent,Set.compl_setOf,hh] using hm
  simpa [absent,hh] using h.meas (i,j)

theorem obs (h : Edges M μ p) (f : (S → S → Prop) → Prop) :
    MeasurableSet {w | f (M w)} := by
  have he : {w | f (M w)} = ⋃ L, ⋃ _ : f L, {w | M w = L} := by
    ext w
    simp
  rw [he]
  exact .iUnion fun _ => .iUnion fun _ => atom h _

def assay (M : Ω → S → S → Prop) (s r : S) (k : Rates) (E : ℕ) (w : Ω) :=
  mass (M w) s r k E (initial S)

theorem expect (h : Edges M μ p) (s r : S) (k : Rates) (E : ℕ) :
    Integrable (assay M s r k E) μ := by
  haveI := h.indep.isProbabilityMeasure
  have hm : Measurable (assay M s r k E) :=
    fun U _ => obs h (fun R => mass R s r k E (initial S) ∈ U)
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  refine Filter.Eventually.of_forall fun w => ?_
  have hi := interval_mass (M w) s r k E (initial S)
  rw [Real.norm_eq_abs,assay,abs_of_nonneg hi.1]
  exact hi.2

theorem upper_probability (h : Edges M μ p) (s r : S) (k : Rates) (E : ℕ) :
    μ.real {w | 0 < assay M s r k E w} ≤
      (1-(1-p)^(Fintype.card S-1))^(Fintype.card S-1) :=
  h.necessary s _ (fun _ hw => ((entry _ _ _ _ _).mp hw).2)

theorem full (h : Edges M μ p) (hu : p ≤ 1) (hl : 4*Real.log (Fintype.card S)/Fintype.card S ≤ p)
    (hs : 0 < k.start) (hd : r ≠ s) (E : ℕ) :
    1-2/((Fintype.card S:ℝ)-1) ≤ μ.real {w | 0 < assay M s r k E w ∧ ∀ j, repair (M w) j} ∧
    (1-2/((Fintype.card S:ℝ)-1))*bound k (Fintype.card S) E ≤ ∫ w, assay M s r k E w ∂μ := by
  haveI := h.indep.isProbabilityMeasure
  have hm := Fintype.one_lt_card_iff.mpr ⟨r,s,hd⟩
  have hg := h.high hm hu hl
  constructor
  · refine hg.trans (measureReal_mono (fun w hw => ?_))
    have hh := connected hw
    exact ⟨(entry _ _ _ _ _).mpr ⟨hs,hh s⟩,(connects hh hd).1⟩
  have hb : MeasurableSet (bad M)ᶜ := by
    have hc (A : Finset S) : MeasurableSet (closed M A) :=
      obs h (fun R => ∀ i ∈ A, ∀ j ∉ A, ¬R i j)
    exact .compl (.iUnion fun _ => .iUnion fun _ => .iUnion fun _ => .iUnion fun _ =>
      (hc _).union (hc _))
  have hi := expect h s r k E
  have he : 0 ≤ bound k (Fintype.card S) E := by
    have := k.hg
    have := k.hi
    have := k.hc
    have hc := rate_pos k s
    unfold rate at hc
    unfold bound
    positivity
  apply le_trans (mul_le_mul_of_nonneg_right hg he)
  rw [← smul_eq_mul,← setIntegral_const]
  refine le_trans (setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn hb ?_)
    (setIntegral_le_integral hi (Filter.Eventually.of_forall
      fun _ => (interval_mass _ _ _ _ _ _).1))
  intro w hw
  exact (build r k E (connected hw s)).trans (le_mass _ _ _ _ _ _ _)

end RenewableSelfRevision.GraphAudit
