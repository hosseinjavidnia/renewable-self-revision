import RenewableSelfRevision.Joint.Pressure

noncomputable section
namespace RenewableSelfRevision.Joint
open Markov Markov.Law Coefficient Lower Filter Topology
open scoped Classical InnerProductSpace
variable {S A ι E V : Type*} [Fintype S] [Fintype A] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (R : ι → S → A → List ℝ)
  (ℓ : ι → E →L[ℝ] ℝ) (P : E →L[ℝ] V)
  {D : Set (ι → ℝ)} {γ : ℝ}

def circulating :=
  ∃ (j : ι) (i : S) (w : List A), Q.admissible i w ∧ Q.last i w = i ∧
    0 < Q.accumulated (net (R j)) i w

theorem strict (hd : Geometry D γ) (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (h : circulating Q R) : threshold Q o Y ℓ P D < 0 := by
  obtain ⟨j,i,w,ha,hloop,hp⟩ := h
  have v : 0 < Wiener.energy (lawMap Q o Y) (ℓ j) := by
    apply NNReal.coe_pos.mp
    rw [lawMap,driver_energy]
    apply Q.directional_positive o Y _ ha hloop
    rwa [dir_eval,← Q.read_total Y (ℓ j) (he j)]
  apply lt_of_le_of_lt (ciInf_le (pressure_lower_bound Q o Y ℓ P hd) (0:V))
  rw [pressureAt,map_zero]
  exact Upper.zero_price_negative _ _ _ hd.down hd.nn hd.compact.isClosed hd.pos hd.box
    j (fun y hy => hd.cap y hy j) v

end RenewableSelfRevision.Joint
