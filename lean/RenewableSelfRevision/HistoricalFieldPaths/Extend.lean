import RenewableSelfRevision.HistoricalFieldPaths.Lift

/-! Prefix preservation and comparison of the recorded and physical first jumps. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace System
variable {D E : Type*} [MeasurableSpace D] [MeasurableSpace E] [TopologicalSpace E]
    (S : System D E)
open Tape

omit [MeasurableSpace E] in
def Keeps (x y : Memory E) (s : ℝ) :=
  y.1.1 = x.1.1+s ∧ ∀ u, u ≤ x.1.1 → read y u = read x u

omit [MeasurableSpace E] in
theorem keeps_start (x : Memory E) : Keeps x x 0 := ⟨(add_zero _).symm,fun _ _ => rfl⟩

theorem keeps_write {x y : Memory E} (w : D) {s u : ℝ} (h : Keeps x y s)
    (hs : 0 ≤ s) (hu : s ≤ u) : Keeps x (S.write w s u y) u := by
  refine ⟨by simp only [write,h.1];ring,fun v hv => ?_⟩
  refine Eq.trans ?_ (h.2 v hv)
  have he : v ≤ y.1.1 := by linarith [h.1]
  rcases he.eq_or_lt with rfl|he
  · rcases hu.eq_or_lt with rfl|hu
    · rw [S.write_start]
    have hh : y.1.1 < y.1.1+(u-s) := by linarith
    simp [Tape.read,write,record,hh,S.base.start]
  have hh : v < y.1.1+(u-s) := by linarith
  simp [Tape.read,write,record,hh,he,not_le.mpr he]

omit [MeasurableSpace E] in
theorem keeps_update {x y : Memory E} {u : ℝ} (h : Keeps x y u) (hu : 0 < u) (z : E) :
    Keeps x ((y.1.1,z),y.2) u := by
  refine ⟨h.1,fun v hv => ?_⟩
  have he : v < y.1.1 := by linarith [h.1]
  simpa only [Tape.read,if_pos he] using h.2 v hv

theorem first {x y : Memory E} (w : D) {s : ℝ} (h : Keeps x y s) (hs : 0 ≤ s) (t : ℝ)
    {f : Lift D (Memory E) → ℝ≥0∞} {g : Lift D E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (he : ∀ u, s < u → u ≤ t → ∀ v, Keeps x v u → f ((u,w),v) = g ((u,w),v.1.2)) :
    (∫⁻ v, f v ∂S.recorded.run.first t ((s,w),y)) =
      ∫⁻ v, g v ∂S.base.run.first t ((s,w),y.1.2) := by
  rw [Interlace.first_test _ _ _ hf,Interlace.first_test _ _ _ hg]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  let z := S.write w s u y
  have hk : Keeps x z u := S.keeps_write w h hs hu.1.le
  have hm : Measurable (fun v => f ((u,w),v)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have ep : S.recorded.run.p ((s,w),y) u = S.base.run.p ((s,w),y.1.2) u := rfl
  rw [ep]
  refine congrArg (S.base.run.p ((s,w),y.1.2) u * ·) ?_
  refine Eq.trans (S.recorded.mark_test w u z hf) ?_
  refine Eq.trans (S.jump_test z hm) ?_
  refine Eq.trans ?_ (S.base.mark_test w u z.1.2 hg).symm
  exact lintegral_congr_ae (Eventually.of_forall fun v => he u hu.1 hu.2 _
    (keeps_update hk (hs.trans_lt hu.1) v))

end System

end RenewableSelfRevision.HistoricalFieldPaths
