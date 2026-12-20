import RenewableSelfRevision.Reversal.Identification
import RenewableSelfRevision.RobinPass.Endpoint
import RenewableSelfRevision.Multiplier.Law

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Sensitivity Transport
open scoped Classical InnerProductSpace

variable {S A E κ : Type*} [Fintype S] [Fintype A] [Fintype κ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (Q : Law S A) (o : S) (Y : S → A → E) (g : E →L[ℝ] ℝ)

def read (i : S) (a : A) := g (Y i a)

omit [MeasurableSpace E] [BorelSpace E] in
theorem evaluate (hz : Sensitivity.mean (read Y g) o Q = 0) :
    Joint.covariance Q o Y g g = covariance (read Y g) (read Y g) o Q := by
  have he (i : S) : g (Q.liftSolve o (Q.row Y) i) = solution (read Y g) o Q i := by
    have hh := Q.lift_inner o (Q.row Y) (dir g) i
    have hh' (x : E) : ⟪dir g,x⟫_ℝ = g x := (real_inner_comm _ _).trans (dir_eval g x)
    simp only [hh',row,map_sum,map_smul,smul_eq_mul] at hh
    exact hh
  have hv (i : S) (a : A) : g (Q.correct o Y i a) = innovation (read Y g) o Q i a := by
    simp only [correct,corrector,map_sub,map_add,he,innovation,hz,sub_zero]
    rw [read]
    ring
  simp only [Joint.covariance_eval,covariance,mean_weight,row,smul_eq_mul,hv]

theorem scalar (ℓ : κ → E →L[ℝ] ℝ) (j : κ) (hj : ∀ i, i = j)
    (hz : Sensitivity.mean (read Y (ℓ j)) o Q = 0)
    (hv : 0 < covariance (read Y (ℓ j)) (read Y (ℓ j)) o Q) :
    Service.chi (ContinuousLinearMap.pi ℓ) (Lower.lawMap Q o Y) =
      π^2 * covariance (read Y (ℓ j)) (read Y (ℓ j)) o Q / 8 := by
  let k := fun _ : Unit => ℓ j
  have he (T : ℝ) : Service.strictEvent (ContinuousLinearMap.pi ℓ) T =
      Service.strictEvent (ContinuousLinearMap.pi k) T := by
    ext w
    constructor
    · rintro ⟨b,hb,hw⟩
      exact ⟨b,hb,fun t _ => hw t j⟩
    rintro ⟨b,hb,hw⟩
    refine ⟨b,hb,fun t i => ?_⟩
    rw [hj i]
    exact hw t ()
  have hc : Service.chi (ContinuousLinearMap.pi ℓ) (Lower.lawMap Q o Y) =
      Service.chi (ContinuousLinearMap.pi k) (Lower.lawMap Q o Y) := by
    simp only [Service.chi, Service.strictMass, he]
  have hσ := (Multiplier.variance_covariance Q o Y k).trans (evaluate Q o Y (ℓ j) hz)
  unfold Multiplier.lawVariance at hσ
  rw [hc,RobinPass.single_chi _ _ (hv.trans_eq hσ.symm),hσ]

end RenewableSelfRevision.Reversal
