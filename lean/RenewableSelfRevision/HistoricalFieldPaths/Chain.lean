import RenewableSelfRevision.HistoricalFieldPaths.Projection

/-! Pair and marginal integrals for a homogeneous Ionescu–Tulcea chain. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldPaths
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Chain
variable {E : Type*} [MeasurableSpace E] (K : Kernel E E) [IsMarkovKernel K]

abbrev Prefix (E : Type*) (n : ℕ) := Finset.Iic n → E
def last (n : ℕ) : Finset.Iic n := ⟨n,Finset.mem_Iic.mpr le_rfl⟩
def step (n : ℕ) : Kernel (Prefix E n) E :=
  K.comap (fun p => p (last n)) (measurable_pi_apply _)

instance step_prob (n : ℕ) : IsMarkovKernel (step K n) := by unfold step; infer_instance

def full (x : E) : Measure (ℕ → E) :=
  Kernel.traj (X:=fun _ => E) (step K) 0 (fun _ => x)
def pre (x : E) (n : ℕ) : Measure (Prefix E n) :=
  Kernel.partialTraj (X:=fun _ => E) (step K) 0 n (fun _ => x)

instance prob (x : E) : IsProbabilityMeasure (full K x) := by unfold full; infer_instance

theorem initial_segment (x : E) (n : ℕ) {f : Prefix E n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂pre K x n) =
      ∫⁻ z, f (Preorder.frestrictLe («π»:=fun _ => E) n z) ∂full K x := by
  rw [pre,full,← Kernel.traj_map_frestrictLe_apply,lintegral_map hf
    (Preorder.measurable_frestrictLe n)]

theorem successor (x : E) (n : ℕ) {f : Prefix E (n+1) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p, f p ∂pre K x (n+1)) =
      ∫⁻ p, ∫⁻ y, f (IicProdIoc (X:=fun _ => E) n (n+1)
        (p,MeasurableEquiv.piSingleton (X:=fun _ => E) n y)) ∂K (p (last n)) ∂pre K x n := by
  have hm := measurable_IicProdIoc (X:=fun _ : ℕ => E) (m:=n) (n:=n+1)
  have he := (MeasurableEquiv.piSingleton (X:=fun _ => E) n).measurable
  have hg : Measurable (fun z => f (IicProdIoc (X:=fun _ => E) n (n+1) z)) := hf.comp hm
  rw [pre,Kernel.partialTraj_succ_of_le (Nat.zero_le n),Kernel.lintegral_map _ hm _ hf,
    Kernel.lintegral_comp _ _ _ hg]
  refine lintegral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [Kernel.lintegral_prod _ _ _ hg,Kernel.id_apply,lintegral_dirac' _ hg.lintegral_prod_right']
  have hh : Measurable (fun z => f (IicProdIoc (X:=fun _ => E) n (n+1) (p,z))) :=
    hg.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.lintegral_map _ he _ hh]
  rfl

end Chain

end RenewableSelfRevision.HistoricalFieldPaths
