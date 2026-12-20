import RenewableSelfRevision.HistoricalFieldPaths.Tape

/-! Recording of the physical path during each no-jump trajectory. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

structure System (D E : Type*) [MeasurableSpace D] [MeasurableSpace E] [TopologicalSpace E] where
  base : Switch D E
  cont : ∀ w s x, Continuous (fun t => base.move w s t x)

namespace System
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] [TopologicalSpace E]
    (S : System D E)
open Tape

def write (w : D) (s t : ℝ) (x : Memory E) : Memory E :=
  ((x.1.1 + (t-s), S.base.move w s t x.1.2),
    record x.2 x.1.1 (x.1.1+(t-s)) (fun u => S.base.move w s (u-x.1.1+s) x.1.2)
      ((S.cont w s x.1.2).comp (by fun_prop)))

theorem write_start (w : D) (s : ℝ) (x : Memory E) :
    S.write w s s x = x := by
  apply Prod.ext
  · simp [write,S.base.start]
  apply Subtype.ext
  funext u
  simp [write,record]

theorem write_comp (w : D) (s u t : ℝ) (x : Memory E) (hs : s ≤ u) (ht : u ≤ t) :
    S.write w u t (S.write w s u x) = S.write w s t x := by
  have he : x.1.1+(u-s)+(t-u) = x.1.1+(t-s) := by ring
  apply Prod.ext
  · simp [write,S.base.restart w _ _ _ _ hs ht,he]
  apply Subtype.ext
  funext v
  simp only [write,record,he]
  by_cases hv : x.1.1+(u-s) ≤ v ∧ v < x.1.1+(t-s)
  · rw [if_pos hv,if_pos (show x.1.1 ≤ v ∧ v < x.1.1+(t-s) from ⟨by linarith [hv.1],hv.2⟩),
      show v-(x.1.1+(u-s))+u = v-x.1.1+s by ring,
      S.base.restart _ _ _ _ _ hs (by linarith [hv.1])]
  rw [if_neg hv]
  have e : (x.1.1 ≤ v ∧ v < x.1.1+(u-s)) ↔ x.1.1 ≤ v ∧ v < x.1.1+(t-s) := by
    constructor
    · exact fun h => ⟨h.1,by linarith [h.2]⟩
    exact fun h => ⟨h.1,lt_of_not_ge fun ge => hv ⟨ge,h.2⟩⟩
  simp only [e]

theorem motion_meas {Z : Type*} [MeasurableSpace Z] {w : Z → D} {s t : Z → ℝ} {x : Z → E}
    (hw : Measurable w) (hs : Measurable s) (ht : Measurable t) (hx : Measurable x) :
    Measurable (fun z => S.base.move (w z) (s z) (t z) (x z)) :=
  S.base.motion.comp (((hs.prodMk hw).prodMk hx).prodMk ht)

theorem write_meas :
    Measurable (fun z : Lift D (Memory E) × ℝ =>
      S.write z.1.1.2 z.1.1.1 z.2 z.1.2) := by
  unfold write
  refine Measurable.prodMk (Measurable.prodMk (by fun_prop) ?_) ?_
  · apply S.motion_meas <;> fun_prop
  refine Measurable.subtype_mk (measurable_pi_iff.mpr fun u => ?_)
  have hm : Measurable (fun z : Lift D (Memory E) × ℝ => z.1.2.1.1) := by fun_prop
  have hn : Measurable (fun z : Lift D (Memory E) × ℝ => z.1.2.1.1+(z.2-z.1.1.1)) := by fun_prop
  refine Measurable.ite ((measurableSet_le hm (measurable_const (a:=u))).inter
    (measurableSet_lt (measurable_const (a:=u)) hn)) ?_ ?_
  · apply S.motion_meas <;> fun_prop
  exact (eval u).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))

end System

end RenewableSelfRevision.HistoricalFieldPaths
