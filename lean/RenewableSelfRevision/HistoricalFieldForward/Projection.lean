import RenewableSelfRevision.HistoricalFieldForward.Correlation
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Gaussian
open HistoricalFieldPaths HistoricalFieldAudit Cycle
open scoped NNReal
variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι] [T2Space X] [TopologicalSpace.PseudoMetrizableSpace X]
    (G : Gate (X × (ι → ℝ))) (b : Background X) (m : ι → Mode) {r : ℝ} (hr : 0 < r)
local notation "T" => State (Fin 6) X ι
local notation "K" => Channels.kernel (channels hr) G b m 0
local notation "S" => Channels.law (channels hr) G b m 0
local notation "L" => Switch.run (Channels.law (channels hr) G b m 0)
local notation "J" => Construction.law (channels hr) G b m 0

variable (x : State (Fin 6) X ι) {f : (ι → ℝ) → ℝ} (hf : Continuous f)
    (hp : HistoricalFieldAudit.Test f)

def always (ι : Type*) : Gate (Unit × (ι → ℝ)) :=
  ⟨fun _ => 1,1,continuous_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩

include hp in
theorem identified {W : Skeleton (E ι)} (hW : ∀ n : ℕ, W.P n = P m 0 (always ι) hr n)
    {ν : Measure (E ι)} (h : W.Limit ν) :
    (∫ y, f y.2.2 ∂ν) = ∫ y, f y ∂equilibrium m := by
  let F (z : E ι) := f z.2.2
  have hF : HistoricalFieldAudit.Test F :=
    ⟨hp.1.comp (measurable_snd.comp measurable_snd),fun _ => hp.2 _⟩
  let e (y : ι → ℝ) := embed 0 y
  have he : Measurable e := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have ht : Tendsto (fun n => ∫ y, W.eval n F (e y) ∂equilibrium m) atTop
      (𝓝 (∫ _ : ι → ℝ, (∫ z, F z ∂ν) ∂equilibrium m)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => ((W.test hF n).1.comp he).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg ((W.test hF n).2 _).1]
        exact ((W.test hF n).2 _).2)
      (Eventually.of_forall fun x => h (e x) F _ hF)
  have heq (n : ℕ) : (∫ y, W.eval n F (e y) ∂equilibrium m) = ∫ y, f y ∂equilibrium m := by
    refine Eq.trans ?_ (eq_value m ⟨n,Nat.cast_nonneg n⟩ hp)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Skeleton.eval,hW]
    exact evaluate (always ι) (fixed Unit) m hr (e y) (Nat.cast_nonneg n) hp.1
  simp only [heq,integral_const,measureReal_univ_eq_one,one_smul] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end Gaussian

end RenewableSelfRevision.HistoricalFieldForward
