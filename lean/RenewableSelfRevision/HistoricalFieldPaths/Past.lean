import RenewableSelfRevision.HistoricalFieldPaths.Consistent

/-! The filtration contains exactly the measurable past of the projected path. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
open HistoricalFieldClosure.Stopping
namespace Sample
variable {E : Type*} [TopologicalSpace E]

def cutoff (s t : ℝ) := max 0 (min t s)
theorem range {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : cutoff s t ∈ Icc 0 s :=
  ⟨le_max_left ..,max_le hs (min_le_right ..)⟩
theorem clip {s t : ℝ} (hst : s ≤ t) (u : ℝ) :
    cutoff t (cutoff s u) = cutoff s u := by
  rcases le_total 0 s with hs|hs
  · have h := range hs u
    change max 0 (min (cutoff s u) t) = _
    rw [min_eq_left (h.2.trans hst),max_eq_right h.1]
  have h : cutoff s u = 0 := max_eq_left ((min_le_right ..).trans hs)
  rw [h,cutoff,max_eq_left (min_le_left ..)]

def past (s : ℝ) (z : ℕ → Memory E) (u : ℝ) := X z (cutoff s u)
def saved (s : ℝ) (y : Memory E) (u : ℝ) := Tape.read y (cutoff s u)

variable [MeasurableSpace E]
theorem past_meas (s : ℝ) : Measurable (past (E:=E) s) :=
  measurable_pi_iff.mpr fun u => at_time (cutoff s u)
theorem saved_meas (s : ℝ) : Measurable (saved (E:=E) s) :=
  measurable_pi_iff.mpr fun _ => Tape.read_meas _

def filtration (E : Type*) [TopologicalSpace E] [MeasurableSpace E] :
    Filtration ℝ (inferInstance : MeasurableSpace (ℕ → Memory E)) where
  seq t := MeasurableSpace.comap (past (E:=E) t) inferInstance
  le' t := measurable_iff_comap_le.mp (past_meas t)
  mono' := by
    intro s t hst
    rintro A ⟨B,hB,rfl⟩
    let proj (p : ℝ → E) := fun u => p (cutoff s u)
    have hm : Measurable proj := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
    refine ⟨proj ⁻¹' B,hm hB,?_⟩
    have he : proj ∘ past (E:=E) t = past s := by
      funext z u
      simp only [Function.comp,proj,past,clip hst]
    rw [← preimage_comp,he]

theorem adapted (s : ℝ) (hs : 0 ≤ s) :
    Measurable[filtration E s] (fun z => X z s) := by
  intro A hA
  refine ⟨(fun p : ℝ → E => p s) ⁻¹' A,measurable_pi_apply s hA,?_⟩
  ext z
  simp only [mem_preimage,past,cutoff,min_self,max_eq_right hs]

theorem event {s : ℝ} {A : Set (ℕ → Memory E)} (h : MeasurableSet[filtration E s] A) :
    ∃ B : Set (ℝ → E), MeasurableSet B ∧ past s ⁻¹' B = A := h

end Sample

end RenewableSelfRevision.HistoricalFieldPaths
