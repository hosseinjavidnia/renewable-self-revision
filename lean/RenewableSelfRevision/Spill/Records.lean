import RenewableSelfRevision.Spill.Routed
noncomputable section
namespace RenewableSelfRevision.Spill
open Markov Markov.Law Coefficient Lower Upper Filter Topology MeasureTheory Real
open scoped Classical InnerProductSpace
variable {κ ι S A E : Type*} [Fintype S] [Fintype A] [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (service : ℝ → S → List A → Prop)
  (L : κ → S → A → List ℝ) (R : ι → S → A → List ℝ)
  (ℓ : ι → E →L[ℝ] ℝ) {D : Set (ι → ℝ)}
  {γ : ℝ} {e : ℝ → ℝ}
variable (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a)) (hd : Joint.Geometry D γ)
    (hr : Joint.Readiness Q service L R D e)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : E →L[ℝ] V)

def target (hd : Joint.Geometry D γ) :=
  projected (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) P hd
def expectedLoss (hd : Joint.Geometry D γ) :=
  spill (ContinuousLinearMap.pi ℓ) D (lawMap Q o Y) hd

include hy he hL hd hr in
theorem converted (W : ℝ → S → List A → V)
    (hw : ∀ B i w, Q.admissible i w → W B i w = centeredMark Q Y P B i w)
    {δ : ℝ} (hδ : 0 < δ) :
    rare Q service (fun B i w => δ ≤ ‖W B i w + target Q o Y ℓ P hd‖ ∨
      ∃ j, δ ≤ |scaled Q R j B i w - expectedLoss Q o Y ℓ hd j|) := by
  apply smaller Q service (joint_test Q o Y service L R ℓ hy hL he hd hr P hδ)
  filter_upwards with B
  filter_upwards with n i w _ ha _
  rw [hw B i w ha]
  exact id

include hd in
theorem difference :
    0 ≤ Joint.cost Q o Y P ℓ D - Joint.cost Q o Y (0:E →L[ℝ] ℝ) ℓ D ∧
    (Joint.cost Q o Y P ℓ D = Joint.cost Q o Y (0:E →L[ℝ] ℝ) ℓ D ↔ target Q o Y ℓ P hd = 0) := by
  rw [←sub_eq_zero,extra_cost]
  exact criterion _ _ _ _ hd

end RenewableSelfRevision.Spill
