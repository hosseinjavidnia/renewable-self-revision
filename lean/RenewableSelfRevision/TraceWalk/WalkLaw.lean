import RenewableSelfRevision.TraceWalk.Diagonal

/-! Exact covariance and Gaussian likelihood of the limiting walk. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Markov Markov.Law Wiener
variable (hv : ∀ i, 0 < v i)

theorem walk_diagonal : Diagonal v (noise v hv) := by
  intro g j
  let e : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  have hw : (chain v hv).weight () () = 1 := by simpa using (chain v hv).weight_sum ()
  have he (a : Step ι) :
      g ((noise v hv) (Pi.single ((),a) 1)) * e ((noise v hv) (Pi.single ((),a) 1)) =
        prob v a * clock v * (g (attempted 1 a) * attempted 1 a j) := by
    have hu : walk v hv (Pi.single ((),a) 1) = (chain v hv).vector () (increment v) ((),a) := by
      convert (chain v hv).driver_single () (increment v) ((),a) using 3
    rw [noise,ContinuousLinearMap.comp_apply,hu,vector,hw,one_mul,
      map_smul,read_increment,map_smul,map_smul,map_smul,map_smul]
    simp only [smul_eq_mul]
    change Real.sqrt (prob v a) * (Real.sqrt (clock v) * _) *
        (Real.sqrt (prob v a) * (Real.sqrt (clock v) * attempted 1 a j)) = _
    conv_rhs =>
      lhs
      rw [← Real.sq_sqrt (prob_nonneg v hv a),← Real.sq_sqrt (clock_pos v hv).le]
    ring
  change e (drift (noise v hv) g) = _
  rw [drift_eval,Fintype.sum_prod_type,Fintype.sum_unique,sum_step]
  simp_rw [he]
  rw [Finset.sum_eq_single j]
  · have hc := clock_pos v hv
    simp [attempted,prob]
    field_simp
    ring
  · intro i _ hi
    simp [attempted,Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

theorem walk_drift : readout ι (drift (walk v hv) (price v m)) = m :=
  rate_drift v m (noise v hv) (walk_diagonal v hv) hv

theorem walk_energy : (energy (walk v hv) (price v m) : ℝ) = ∑ i, m i^2/v i :=
  rate_energy v m (noise v hv) (walk_diagonal v hv) hv

end RenewableSelfRevision.TraceWalk
