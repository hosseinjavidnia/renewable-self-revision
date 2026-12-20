import RenewableSelfRevision.Joint.Formula
noncomputable section
namespace RenewableSelfRevision.Spill
open Set MeasureTheory Filter Topology Real Coefficient LogConcave
open scoped NNReal Classical
variable {ι κ E : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T γ : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)

def linearDrift : (E →L[ℝ] ℝ) →ₗ[ℝ] E where
  toFun := Wiener.drift L
  map_add' x y := by unfold Wiener.drift; simp only [ContinuousLinearMap.add_apply]; exact map_add L _ _
  map_smul' c x := by unfold Wiener.drift; simp only [ContinuousLinearMap.smul_apply]; exact map_smul L _ _

def tiltedUse (g : E →L[ℝ] ℝ) (w : C(ℝ≥0,E)) :=
  uses (Upper.resources X) (Wiener.shift (linearDrift L g) w)

omit [Fintype ι] [Fintype κ] in
theorem translate_use (g : E →L[ℝ] ℝ) (w : C(ℝ≥0,E)) (t : ℝ) (j : Empty ⊕ κ) :
    tiltedUse X L g w t j = (t.toNNReal:ℝ) * Upper.resources X j (linearDrift L g) +
      uses (Upper.resources X) w t j := by
  simp only [tiltedUse,uses,NNReal.coe_zero,Wiener.shift,ContinuousMap.add_apply,
    Wiener.line,ContinuousMap.coe_mk,map_sub,map_add,map_smul,smul_eq_mul]
  ring

def move (u : ℕ → timeSet κ T) (n : ℕ) :
    (E →L[ℝ] ℝ) →ₗ[ℝ] Stack Empty κ n :=
  LinearMap.pi fun k => LinearMap.pi fun j =>
    match j with
    | .inl i => nomatch i
    | .inr j =>
      ((((u k.val).val.1.toNNReal:ℝ)-(((u k.val).val.2 j).toNNReal:ℝ)) •
        ((Upper.resources X (.inr j)).toLinearMap.comp (linearDrift L)))

omit [Fintype ι] [Fintype κ] in
theorem shifted (u : ℕ → timeSet κ T) (n : ℕ) (g : E →L[ℝ] ℝ) (w : C(ℝ≥0,E)) :
    stack u (tiltedUse X L g) n w =
      move X L u n g + stack u (uses (Upper.resources X)) n w := by
  ext k j
  rcases j with h|j
  · exact h.elim
  simp only [stack,testVector,translate_use,Pi.add_apply,move,LinearMap.pi_apply,
    LinearMap.smul_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,smul_eq_mul]
  ring

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [Fintype ι] [Fintype κ] [CompleteSpace E] in
theorem use_m (g : E →L[ℝ] ℝ) (t : ℝ) (j : Empty ⊕ κ) :
    Measurable fun w => tiltedUse X L g w t j := by
  simp_rw [translate_use]
  exact measurable_const.add (uses_measurable _ _ _)

end RenewableSelfRevision.Spill
