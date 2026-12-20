import RenewableSelfRevision.Spill.Project
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real Coefficient LogConcave
open scoped NNReal Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T γ : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
open scoped InnerProductSpace
open Multiplier
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : E →L[ℝ] V)
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable (hd : Joint.Geometry G γ) (ht : 0 < T)

def extra := Upper.fullPressure X G L 0 -
  ⨅ z : V, Upper.fullPressure X G L (priceMap P z)

include hd in
omit [DecidableEq ι] [FiniteDimensional ℝ V] in
theorem lower_estimate (z : V) :
    Upper.fullPressure X G L 0 - Upper.fullPressure X G L (priceMap P z) ≤ extra X G L P :=
  sub_le_sub_left (ciInf_le (pressure_bddBelow (Upper.resources X) L (priceMap P)
    (Upper.region_down G hd.down) (Upper.region_nonneg G hd.nn)
    (Upper.region_closed G hd.compact.isClosed) hd.pos hd.box) z) _

/- This lower bound does not require the noise orthogonal to the
resource rows to have nonzero variance. -/
include hd in
theorem lower :
    ∃ h : projected X G L P hd ∈ support (prices L P),
      4*Trace.penalty (prices L P) ⟨projected X G L P hd,h⟩ ≤ extra X G L P := by
  let A := prices L P
  let b := projected X G L P hd
  have hb : b ∈ support A := normal_solution A (load X L (inverse X G L hd))
  let v : support A := ⟨b,hb⟩
  let z := Trace.solve A v
  have he : ⟪b,z⟫_ℝ = ‖A z‖^2 := by
    have hg : gram A z = b := Trace.solve_gram A v
    rw [←hg,gram_eval,real_inner_self_eq_norm_sq]
  refine ⟨hb,?_⟩
  change 4*Trace.penalty A v ≤ _
  rw [Trace.penalty_eq]
  have hu := (price_bounds X G L P hd z).2
  change _ - _ + ⟪b,z⟫_ℝ ≤ ‖A z‖^2/2 at hu
  rw [he] at hu
  apply le_trans _ (lower_estimate X G L P hd z)
  change 4*(‖A z‖^2/8) ≤ _
  linarith

include hd in
theorem upper (h : projected X G L P hd ∈ support (residual X L P)) :
    extra X G L P ≤ 4*Trace.penalty (residual X L P) ⟨projected X G L P hd,h⟩ := by
  let A := residual X L P
  let b := projected X G L P hd
  let v : support A := ⟨b,h⟩
  let y := Trace.solve A v
  have he (z : V) : ⟪b,z⟫_ℝ = ⟪A y,A z⟫_ℝ := by
    have hg : gram A y = b := Trace.solve_gram A v
    rw [←hg,gram_eval]
  rw [extra,Trace.penalty_eq,sub_le_comm]
  apply le_ciInf
  intro z
  have hl := (price_bounds X G L P hd z).1
  change ‖A z‖^2/2 ≤ _ - _ + ⟪b,z⟫_ℝ at hl
  rw [he] at hl
  have hn := sq_nonneg ‖A y - A z‖
  rw [norm_sub_sq_real] at hn
  change _ - 4*(‖A y‖^2/8) ≤ _
  linarith

include hd in
theorem criterion : 0 ≤ extra X G L P ∧
    (extra X G L P = 0 ↔ projected X G L P hd = 0) := by
  obtain ⟨h,hh⟩ := lower X G L P hd
  have hp := Trace.penalty_nonneg (prices L P) ⟨_,h⟩
  have hn : 0 ≤ extra X G L P := by linarith
  refine ⟨hn,?_,?_⟩
  · intro he
    exact (Trace.penalty_zero (prices L P) ⟨_,h⟩).mp (by linarith)
  intro he
  have hv : projected X G L P hd ∈ support (residual X L P) :=
    he.symm ▸ (support (residual X L P)).zero_mem
  have hu := upper X G L P hd hv
  rw [(Trace.penalty_zero _ _).mpr he,mul_zero] at hu
  exact le_antisymm hu hn

end RenewableSelfRevision.Spill
