import RenewableSelfRevision.HistoricalInformation.Cycle
import RenewableSelfRevision.HistoricalInformation.Count
import RenewableSelfRevision.HistoricalInformation.Funding
import RenewableSelfRevision.HistoricalInformation.Affect
import RenewableSelfRevision.HistoricalInformation.SignatureAudit
import RenewableSelfRevision.HistoricalInformation.ClockClass
import RenewableSelfRevision.HistoricalInformation.Masked
import RenewableSelfRevision.Matched.Observation
import RenewableSelfRevision.HistoricalDynamics.Token
import RenewableSelfRevision.HistoricalDynamics.Path
import RenewableSelfRevision.Bridge.Interpretation

namespace RenewableSelfRevision.HistoricalInformation
open Set Filter Topology
variable {X : Type*} {I : ℕ → Type*} [∀ n,Nonempty (I n)]

theorem no_threshold (D : ∀ n,I n → Contrast X)
    (x y : ℕ → X) {B : ℝ} {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    (h : ∀ i n j,(D n j).d (x i) (y i) ≤ ((n:ℝ)+1)*((1+B)*t i))
    {ω : ℝ → ℝ} (hω : ContinuousWithinAt ω (Icc 0 1) 0) (h0 : ω 0 = 0)
    (u : X → Bool) (hc : ∀ i,u (x i) ≠ u (y i))
    (hu : ∀ i,2*|digit (u (x i))-digit (u (y i))| ≤
      ω ((signature D).d (x i) (y i))) : False := by
  refine crossing ht (d:=fun i => (signature D).d (x i) (y i))
    (fun i => ⟨(signature D).nn _ _,diameter D _ _⟩) (fun i => linear D (h i)) hω h0 ?_
  intro i
  have hh := hu i
  have hn := hc i
  revert hh hn
  cases u (x i) <;> cases u (y i) <;> norm_num [digit]

end RenewableSelfRevision.HistoricalInformation
