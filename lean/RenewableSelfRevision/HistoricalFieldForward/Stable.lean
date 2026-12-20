import RenewableSelfRevision.HistoricalFieldForward.ErgodicLaw
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Gaussian

theorem perturb {f g : ℝ → ℝ} {M β a : ℝ} (hb : 0 < β) (hM : 0 ≤ M)
    (hi : ∀ T, IntegrableOn f (Ioc 0 T)) (hj : ∀ T, IntegrableOn g (Ioc 0 T))
    (h : ∀ s ≥ 0, |f s - g s| ≤ M * exp (-β*s))
    (hl : Tendsto (fun t => (∫ s in Ioc 0 t, g s)/t) atTop (𝓝 a)) :
    Tendsto (fun t => (∫ s in Ioc 0 t, f s)/t) atTop (𝓝 a) := by
  have he : Tendsto (fun t => (∫ s in Ioc 0 t, f s - g s) / t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop (a:=M/β) tendsto_id)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
    rw [Real.norm_eq_abs,abs_div,abs_of_pos ht]
    apply div_le_div_of_nonneg_right _ ht.le
    have hu : IntegrableOn (fun s => M * exp (-β*s)) (Ioc 0 T) :=
      (show Continuous (fun s => M * exp (-β*s)) by fun_prop).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self
    have hv : (∫ s in Ioc 0 T, exp (-β*s)) ≤ 1/β := by
      rw [← intervalIntegral.integral_of_le ht.le,intervalIntegral.integral_comp_mul_left exp
        (neg_ne_zero.mpr hb.ne'),integral_exp,mul_zero,exp_zero,smul_eq_mul]
      field_simp
      linarith [exp_pos (-(β*T))]
    refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
      ((hi T).sub (hj T)).abs hu measurableSet_Ioc (fun s hs => h s hs.1.le)).trans ?_)
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hv hM).trans_eq (by ring)
  simpa only [integral_sub (hi _) (hj _),sub_div,sub_add_cancel,zero_add] using he.add hl

end Gaussian
namespace Gaussian
open HistoricalFieldPaths HistoricalFieldAudit Cycle
open scoped NNReal
variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [SecondCountableTopology X] [Fintype ι]
    (G : Gate (Profile X × (ι → ℝ))) (P : Heat X) (m : ι → Mode) {r : ℝ} (hr : 0 < r)
    {β : ℝ} (hb : 0 < β) (g : Profile X) {w : Profile X} (hw : ∀ t ≥ 0, P.flow β g t w = w)
    (x : State (Fin 6) (Profile X) ι)
local notation "J" => Construction.law (channels hr) G (P.background β g) m 0

include hw hb in
theorem stable {a : ℝ} (ha : 0 < a)
    (hg : ∀ u v z, |G.read (u,z) - G.read (v,z)| ≤ ‖u-v‖)
    (hl : ∀ᵐ z ∂(J) x, Tendsto (fun t => (∫ s in Ioc 0 t, G.read (w,(Sample.X z s).2.2))/t)
      atTop (𝓝 a)) :
    ∀ᵐ z ∂(J) x, ∀ j k : Fin 6, Tendsto
      (fun t => Pay.labels j k (Recorder.visits z t) / t) atTop (𝓝 (r*a/3)) := by
  have he : ∀ᵐ z ∂(J) x, Tendsto (fun t => (∫ s in Ioc 0 t, G.read (Sample.X z s).2)/t)
      atTop (𝓝 a) := by
    filter_upwards [Construction.autonomous (channels hr) G (P.background β g) m 0 x,hl] with z hz hz'
    have hm : Measurable (Sample.X z) :=
      Sample.sample_meas.comp (measurable_const.prodMk measurable_id)
    have hi : HistoricalFieldAudit.Test (fun s => G.read (Sample.X z s).2) G.B :=
      ⟨G.hc.measurable.comp (measurable_snd.comp hm),fun _ => G.bounds _⟩
    have hj : HistoricalFieldAudit.Test (fun s => G.read (w,(Sample.X z s).2.2)) G.B :=
      ⟨G.hc.measurable.comp (measurable_const.prodMk (measurable_snd.comp
        (measurable_snd.comp hm))),fun _ => G.bounds _⟩
    refine perturb hb (norm_nonneg (x.2.1-w)) (fun _ => hi.int _) (fun _ => hj.int _) ?_ hz'
    intro s hs
    refine (hg (Sample.X z s).2.1 w _).trans ?_
    have h := P.stability β g hs x.2.1 w
    rw [hw s hs] at h
    simpa [hz s hs,Heat.background,max_eq_left hs,mul_comm] using h
  filter_upwards [Recorder.mature G (P.background β g) m 0 hr x ha he] with z hz
  exact hz.2

end Gaussian

end RenewableSelfRevision.HistoricalFieldForward
