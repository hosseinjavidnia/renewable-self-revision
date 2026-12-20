import RenewableSelfRevision.Lower.Combine
import RenewableSelfRevision.Join.Event
import RenewableSelfRevision.Coefficient.Projected

/-! Resolve the kinematic conditions on the forced offset on the covariance
support. Forced resource coordinates and projected mark spaces may be empty. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Filter Topology
open scoped Classical InnerProductSpace
variable {S A κ I F E V : Type*} [Fintype S] [Fintype A] [Fintype I] [Fintype F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : I ⊕ F → E →L[ℝ] ℝ) (P : E →L[ℝ] V)
  (D : Set (I ⊕ F → ℝ)) {T δ : ℝ} (ht : 0 < T) (x : I → ℝ)

abbrev lawMap := Q.driver o (Q.correct o Y)
abbrev reduced := projectedMark ℓ (lawMap Q o Y) P
abbrev openSet (δ : ℝ) :=
  Join.event ℓ ht.le x D (Join.offsets ℓ (lawMap Q o Y)) δ

omit [Fintype F] in
theorem decomposition :
    decomposes Q o Y (Join.forced ℓ) (reduced Q o Y ℓ P) P := by
  obtain ⟨B,hB⟩ := forced_mark_factor (driverForced ℓ (lawMap Q o Y)) (driverMark (lawMap Q o Y) P)
  refine ⟨(residual ℓ (lawMap Q o Y) P).subtypeL,B.toContinuousLinearMap,?_⟩
  rintro _ ⟨v,rfl⟩
  let U := residual ℓ (lawMap Q o Y) P
  change P (lawMap Q o Y v) = (U.orthogonalProjection (P (lawMap Q o Y v))).val +
    B (driverForced ℓ (lawMap Q o Y) v)
  rw [hB,Submodule.coe_orthogonalProjection_apply]
  change P (lawMap Q o Y v) = U.starProjection (P (lawMap Q o Y v)) +
    (P (lawMap Q o Y v) - U.starProjection (P (lawMap Q o Y v)))
  abel

theorem movement (hd : 0 ≤ δ) :
    moves Q o (Q.correct o Y) ht (openSet Q o Y ℓ D ht x δ) (Join.update ℓ ht.le)
      Join.pos (Join.forced ℓ) :=
  fun _ _ he _ hs => (Join.valid ℓ (lawMap Q o Y) ht.le x D hd he (hs _)).1

theorem certificate (hd : 0 ≤ δ) :
    witnesses Q o Y ht (openSet Q o Y ℓ D ht x δ) (Join.update ℓ ht.le)
      ℓ (Join.start x) D (8*δ) :=
  fun _ _ he _ hs => (Join.valid ℓ (lawMap Q o Y) ht.le x D hd he (hs _)).2

end RenewableSelfRevision.Lower
