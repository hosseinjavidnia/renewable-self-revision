import RenewableSelfRevision.Reversal.Poisson
import RenewableSelfRevision.Reversal.Circuits
import RenewableSelfRevision.Sensitivity.Lift
import RenewableSelfRevision.Routed.Regimes

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Sensitivity Transport
open scoped Classical

variable {S A V : Type*} [Fintype S] [Fintype A] [Nonempty S] [Fintype V]
  (M : Block S A) (R : Routes M.eigen.law V) (o : S) (W : S → A → ℝ)

theorem lifted_variance :
    covariance (pull (R.mode o) W) (pull (R.mode o) W) (R.start o) (R.lifted o) =
      covariance W W o M.eigen.law := by
  letI : Nonempty (R.Lift o) := ⟨R.start o⟩
  have hh := pull_curvature M (R.lifted o) (R.mode o) W 0
    (by rw [tilt_zero]; exact routed_projection M R o)
  unfold Sensitivity.current at hh
  rw [(curvature (pull (R.mode o) W) (R.start o) _).1, (curvature W o _).1,
    law_ofLaw] at hh
  exact hh

/-- The measured net work appears on an identifiable carried label
at every positive slot. Other labels and within-edge payment order
stay in the original route law. -/
structure Work (M : Block S A) (R : Routes M.eigen.law V) (o : S)
    (W : S → A → ℝ) (f : ℝ) where
  line : R.Label o
  units : ∀ i a, 0 < (R.lifted o).p i a →
    net (R.lists o line) i a = W (R.mode o i) a - f
  cut : R.Cut
  pass : ∀ l, l ≠ line → drift M R o l ≤ 0

namespace Work
variable {M R o W} {f : ℝ} (h : Work M R o W f)

theorem identity :
    drift M R o h.line = M.localMean W o - f ∧
    covariance (net (R.lists o h.line)) (net (R.lists o h.line)) (R.start o) (R.lifted o) =
      covariance W W o M.eigen.law := by
  have hh := affine_law (Q := R.lifted o) (W := net (R.lists o h.line))
    (J := pull (R.mode o) W) (R.start o) 1 (-f) 0 (fun i a hp => by
      simp only [h.units i a hp,pull,one_mul,Pi.zero_apply,add_zero,neg_zero,sub_eq_add_neg])
  have he : Sensitivity.mean (pull (R.mode o) W) (R.start o) (R.lifted o) =
      M.localMean W o := Routed.lifted_mean R o (M.eigen.law.row W)
  rw [lifted_variance,he,one_pow,one_mul,one_mul,←sub_eq_add_neg] at hh
  exact hh

include h in
theorem retains :
    IsLUB ((fun B => factor (survival M R o B)) '' Set.Ici 0) M.eigen.root ↔
      M.localMean W o ≤ f := by
  rw [Routed.service_criterion]
  constructor
  · intro hp
    exact sub_nonpos.mp (h.identity.1 ▸ hp.2 h.line)
  intro hf
  refine ⟨h.cut,fun l => ?_⟩
  by_cases he : l = h.line
  · rw [he,h.identity.1]; exact sub_nonpos.mpr hf
  exact h.pass _ he

theorem fluctuates (he : f = M.localMean W o) :
    Routed.moving R o h.line ↔ 0 < covariance W W o M.eigen.law := by
  rw [← h.identity.2]
  exact circulation (R.lifted o) _ (R.start o) (h.identity.1.trans (sub_eq_zero.mpr he.symm))

end Work
end RenewableSelfRevision.Reversal
