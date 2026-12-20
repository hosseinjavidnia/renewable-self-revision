import RenewableSelfRevision.Chamber.Stop

/-! No assumption that the first rebuild has a point atom. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
open Set
variable {H : Type*}
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Tape
variable [MeasurableSpace H] (k : Kernel H (Outcome H)) [IsMarkovKernel k]
  {A : Set H} (ha : MeasurableSet A) (D : ℝ)
include ha

theorem measurable_follow :
    Measurable (fun y : ℝ × H => follow k y.2 (D-y.1) A) := by
  let B : Set ((ℝ × H) × Outcome H) := {u | u.2 ∈ accept A (D-u.1.1)}
  have hm : MeasurableSet B :=
    (measurableSet_le measurable_snd.fst (measurable_const.sub measurable_fst.fst)).inter
      (((measurableSet_singleton true).preimage measurable_snd.snd.fst).inter
        (ha.preimage measurable_snd.snd.snd))
  exact Kernel.measurable_kernel_prodMk_left (κ:=k.comap Prod.snd measurable_snd) hm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {z : Ω → Tape I J O H} {C : Capacity I J} {p : Price I J O} [IsFiniteMeasure μ]
  {R : Set H}

theorem reachable (paid : ∀ ω, Recording C p R (z ω))
    (h : Restarts R μ z k) :
    0 < μ {ω | (z ω).success R A D} ↔
      0 < rebuildLaw R μ z ({y | 0 < follow k y.2 (D-y.1) A} ∩ (Icc 0 D ×ˢ univ)) := by
  have he : Function.support (fun y : ℝ × H => follow k y.2 (D-y.1) A) =
      {y | 0 < follow k y.2 (D-y.1) A} := by
    ext y
    exact Function.mem_support.trans pos_iff_ne_zero.symm
  rw [first_rebuild R μ z k paid h ha D,setLIntegral_pos_iff (measurable_follow k ha D),he]

theorem on_success (paid : ∀ ω, Recording C p R (z ω))
    (h : Restarts R μ z k) :
    ∀ᵐ ω ∂μ, (z ω).success R A D →
      0 < follow k (z ω).atGate.2 (D-(z ω).atGate.1) A := by
  let bad : Set (ℝ × H) := {y | follow k y.2 (D-y.1) A = 0}
  have hb : MeasurableSet bad := (measurable_follow k ha D) (measurableSet_singleton 0)
  let T := finishSet A D ∩ (bad ×ˢ (univ : Set (Outcome H)))
  have ht : MeasurableSet T := (measurable_finish ha D).inter (hb.prod MeasurableSet.univ)
  haveI : IsFiniteMeasure (rebuildLaw R μ z) := by unfold rebuildLaw; infer_instance
  let F := fun ω => ((z ω).atGate,(z ω).outcome R)
  have hzero : (μ.restrict {ω | (z ω).gate R}).map F T = 0 := by
    rw [show (μ.restrict {ω | (z ω).gate R}).map F = _ from h.conditional,
      Measure.compProd_apply ht]
    have hz (y : ℝ × H) : k y.2 (Prod.mk y ⁻¹' T) = 0 := by
      by_cases hy : y ∈ bad
      · apply measure_mono_null (t:=accept A (D-y.1)) _ hy
        exact fun _ hh => hh.1.2
      have hh : Prod.mk y ⁻¹' T = ∅ := by
        ext u
        exact iff_of_false (fun hu => hy hu.2.1) (notMem_empty _)
      rw [hh,measure_empty]
    simp only [Kernel.comap_apply,hz,lintegral_zero]
  rw [Measure.map_apply h.joint ht,Measure.restrict_apply (h.joint ht)] at hzero
  rw [ae_iff]
  apply measure_mono_null _ hzero
  intro ω hω
  obtain ⟨hs,hp⟩ := _root_.not_imp.mp hω
  obtain ⟨hg,hw,hh⟩ := (split R (z ω) (paid ω) A D).mp hs
  exact ⟨⟨⟨hw,(correct R (z ω) A _).mpr hh⟩,le_antisymm (not_lt.mp hp) bot_le,trivial⟩,hg⟩

end Tape
end RenewableSelfRevision.Chamber
