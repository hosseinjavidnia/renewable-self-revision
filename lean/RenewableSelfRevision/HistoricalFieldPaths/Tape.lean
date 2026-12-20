import RenewableSelfRevision.HistoricalFieldClosure.All
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

/-! A right-continuous history tape. Advancement records a half-open interval,
leaving the event time to the new state. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

def Right {E : Type*} [TopologicalSpace E] (p : ℝ → E) :=
  ∀ t, ContinuousWithinAt p (Ici t) t
abbrev Tape (E : Type*) [TopologicalSpace E] := {p : ℝ → E // Right p}
abbrev Memory (E : Type*) [TopologicalSpace E] := (ℝ × E) × Tape E

namespace Tape
variable {E : Type*} [TopologicalSpace E]

def tape (x : E) : Tape E := ⟨fun _ => x,fun _ => continuousWithinAt_const⟩
def blank (x : E) : Memory E := ((0,x),tape x)

def record (p : Tape E) (s t : ℝ) (f : ℝ → E) (hf : Continuous f) : Tape E :=
  ⟨fun u => if s ≤ u ∧ u < t then f u else p.1 u,by
    intro u
    by_cases h : s ≤ u ∧ u < t
    · refine hf.continuousWithinAt.congr_of_eventuallyEq ?_ (if_pos h)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.2)] with v hv hv'
      exact if_pos ⟨h.1.trans hv,hv'⟩
    refine (p.2 u).congr_of_eventuallyEq ?_ (if_neg h)
    rcases lt_or_ge u s with hu|hu
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with v hv
      exact if_neg fun e => (not_le.mpr hv) e.1
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact if_neg fun e => h ⟨hu,lt_of_le_of_lt hv e.2⟩⟩

def read (z : Memory E) (t : ℝ) : E := if t < z.1.1 then z.2.1 t else z.1.2

theorem right (z : Memory E) : Right (read z) := by
  intro t
  by_cases ht : t < z.1.1
  · refine (z.2.2 t).congr_of_eventuallyEq ?_ (if_pos ht)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with v hv
    exact if_pos hv
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (if_neg ht)
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact if_neg (not_lt.mpr ((le_of_not_gt ht).trans hv))

variable [MeasurableSpace E]

@[fun_prop] theorem tape_meas : Measurable (tape (E:=E)) :=
  (measurable_pi_iff.mpr (fun _ => measurable_id)).subtype_mk

@[fun_prop] theorem blank_meas : Measurable (blank (E:=E)) :=
  (measurable_const.prodMk measurable_id).prodMk tape_meas

@[fun_prop] theorem eval (t : ℝ) : Measurable (fun p : Tape E => p.1 t) :=
  (measurable_pi_apply t).comp measurable_subtype_coe

@[fun_prop] theorem read_meas (t : ℝ) : Measurable (fun z : Memory E => read z t) :=
  Measurable.ite (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst))
    ((eval t).comp measurable_snd) (measurable_snd.comp measurable_fst)

end Tape

end RenewableSelfRevision.HistoricalFieldPaths
