import RenewableSelfRevision.Latches.Precision
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
open NormedSpace
open scoped ENNReal Classical

namespace Tank
open Scaling

theorem window : Tendsto forecast atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with W hw
  change 0 < 1/W^2
  positivity

theorem growing {M : ℝ} (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ W : ℝ in atTop, ∀ B : Tank, ∀ r k h d g α β : ℝ,
      majorant r k h d g α β ≤ M →
      let D := B.model r k h d g α β
      rows (B.rateTable r k h d) α β C (forecast W)
        (fun i => baseline D i (forecast W)) (fun i => physicalRow D i (forecast W)) := by
  obtain ⟨C,hC,h⟩ := varying State hM
  refine ⟨C,hC,?_⟩
  filter_upwards [window.eventually h] with W hw
  intro B r k h d g α β hs
  obtain ⟨hQ,hR,hv⟩ := B.bounded r k h d g α β
  exact hw B _ ⟨hQ.trans hs,hR.trans hs,fun i => (hv i).trans hs⟩

theorem third_response {M : ℝ} (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ W : ℝ in atTop, ∀ B : Tank, ∀ r k h d g α β : ℝ,
      majorant r k h d g α β ≤ M → ∀ i : Fin 4, ∀ y : ℝ, |y| ≤ 1 →
      |iteratedDeriv 3 (fun x : ℝ =>
        baseline (B.model (r+x*α) (k+x*β) h d g α β) i (forecast W)) y| ≤
          C*(forecast W)^3 := by
  obtain ⟨C,hC,h⟩ := Families.third_dimension (fun B : Tank => Gen B.State) hM
  refine ⟨C,hC,?_⟩
  filter_upwards [window.eventually h] with W hw
  intro B r k h d g α β hs i y hy
  let D := B.model r k h d g α β
  obtain ⟨hQ,hR,hv⟩ := B.bounded r k h d g α β
  have he (x : ℝ) :
      baseline (B.model (r+x*α) (k+x*β) h d g α β) i (forecast W) =
        response (readMargin D i) (D.Q+x • D.R) (forecast W) := by
    change response (readMargin D i) (B.dynamics (r+x*α) (k+x*β) h d g) _ = _
    rw [B.affine]; rfl
  simp_rw [he]
  exact hw B (readMargin D i) D.Q D.R y ((read_bound D i).trans ((hv i).trans hs))
    (hQ.trans hs) (hR.trans hs) hy

end Tank
end RenewableSelfRevision.Latches
