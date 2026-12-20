import RenewableSelfRevision.HistoricalFieldPaths.Chain

/-! The marginal and pair laws on the infinite sequence are exact. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Chain
variable {E : Type*} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K]

theorem initial (x : E) {f : E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (z 0) ∂full K x) = f x := by
  have hm : Measurable (fun p : Prefix E 0 => f (p (last 0))) :=
    hf.comp (measurable_pi_apply _)
  refine Eq.trans (initial_segment K x 0 hm).symm ?_
  rw [pre,Kernel.partialTraj_self,Kernel.id_apply,lintegral_dirac' _ hm]

theorem pair (x : E) (n : ℕ) {f : E × E → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f (z n,z (n+1)) ∂full K x) =
      ∫⁻ z, ∫⁻ y, f (z n,y) ∂K (z n) ∂full K x := by
  let k : Finset.Iic (n+1) := ⟨n,Finset.mem_Iic.mpr n.le_succ⟩
  let g (p : Prefix E (n+1)) := f (p k,p (last (n+1)))
  have hg : Measurable g := hf.comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  have hm : Measurable (fun p : Prefix E n => ∫⁻ y, f (p (last n),y) ∂K (p (last n))) :=
    (hf.lintegral_kernel_prod_right' (κ:=K)).comp (measurable_pi_apply (last n))
  refine Eq.trans (initial_segment K x (n+1) hg).symm ?_
  refine Eq.trans (successor K x n hg) ?_
  refine Eq.trans ?_ (initial_segment K x n hm)
  refine lintegral_congr_ae (Eventually.of_forall fun p =>
    lintegral_congr_ae (Eventually.of_forall fun y => ?_))
  simp [g,IicProdIoc,k,last,MeasurableEquiv.piSingleton]

theorem pair_ae (x : E) (n : ℕ) {A : Set (E × E)} (hA : MeasurableSet A)
    (h : ∀ z, ∀ᵐ y ∂K z, (z,y) ∈ A) :
    ∀ᵐ z ∂full K x, (z n,z (n+1)) ∈ A := by
  have hm : Measurable (fun z : ℕ → E => (z n,z (n+1))) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have he : Measurable (Aᶜ.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hA.compl
  rw [ae_iff]
  change full K x ((fun z => (z n,z (n+1))) ⁻¹' Aᶜ) = 0
  rw [← Measure.map_apply hm hA.compl,← setLIntegral_one,
    ← lintegral_indicator hA.compl,lintegral_map he hm,pair _ _ _ he]
  refine Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) (by simp)
  refine Eventually.of_forall fun z =>
    Eq.trans (lintegral_congr_ae (g:=fun _ => 0) ?_) (by simp)
  filter_upwards [h (z n)] with y hy
  exact indicator_of_notMem (notMem_compl_iff.mpr hy) _

end Chain

end RenewableSelfRevision.HistoricalFieldPaths
