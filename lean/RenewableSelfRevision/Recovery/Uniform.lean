import RenewableSelfRevision.Recovery.Forecast
noncomputable section
namespace RenewableSelfRevision.Recovery
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation
open scoped RealInnerProductSpace Classical

variable {i : Plant} {C p ε : ℝ}
open RenewableSelfRevision.Latches RenewableSelfRevision.JointLearning
namespace Forecast
variable {B : Tank} {d g α β s t : ℝ}

theorem sensitivity_limit (ha : Allowed B d p) (hα : |α| ≤ 1) (hβ : |β| ≤ 1)
    (j : Fin 4) : |sensitivity (env B d p) α β j| ≤ 1 := by
  fin_cases j
  · have hh : (α*B.a+β*B.b)/((B.W:ℝ)+2) = (α+β)/1000 := by
      rw [ha.both,ha.debit];field_simp
    change |-(α*B.a+β*B.b)/((B.W:ℝ)+2)| ≤ 1
    rw [neg_div,abs_neg,hh,abs_le]
    constructor <;>linarith [(abs_le.mp hα).1,(abs_le.mp hα).2,(abs_le.mp hβ).1,(abs_le.mp hβ).2]
  · change |(0:ℝ)| ≤ 1;norm_num
  · change |α/2| ≤ 1;rw [abs_div];norm_num;linarith
  change |β/2| ≤ 1;rw [abs_div];norm_num;linarith

theorem leading (ha : Allowed B d p) (β : ℝ) :
    let X := env B d p
    leadingGradient X 1 0 = decline X 0 / 1000 ∧
    leadingGradient X 0 β = β*(decline X 0 / 1000 - decline X 3 / 2) := by
  intro X
  obtain ⟨_,h0,_,h2,h3,_⟩ := bands ha
  have hw (a : ℝ) : a*X.b1/(X.W+2) = a/1000 := by
    change a*B.a/((B.W:ℝ)+2) = _
    rw [ha.debit]
    field_simp
  have hb : X.b2 = X.b1 := congrArg Nat.cast ha.both
  rw [leadingGradient,leadingGradient,measured_first_coefficient,
    measured_second_coefficient,hb,hw,
    max_eq_right (show 0 ≤ decline X 0 by linarith [h0.1]),
    max_eq_left (show decline X 2 ≤ 0 by linarith),
    max_eq_right (show 0 ≤ decline X 3 by linarith [h3.1])]
  simp

def omega (B : Tank) (d p u : ℝ) (L : Fin 4 → ℝ) :=
  weights u (shortfall (start (env B d p)) L)

theorem corrected {u : ℝ} {M L J : Fin 4 → ℝ}
    (ha : Allowed B d p) (ht : 0 < t) (hC : 0 < C) (hx : (C+1)*t < 0.5)
    (hu : u ∈ Icc (0:ℝ) 1) (hα : |α| ≤ 1) (hβ : |β| ≤ 1)
    (h : rows (env B d p) α β C t M J) (hl : ∀ i, 0 ≤ M i-L i ∧ M i-L i ≤ t^2) :
    let X := env B d p
    let q := shortfall (start X) L
    (0 < q 0 ∧ 0 < q 1 ∧ q 2 = 0 ∧ 0 < q 3) ∧
    |gradient (omega B d p u L) J - t*(u/baseMass X * leadingGradient X α β)| ≤
      (3*C+2)*t^2 := by
  intro X q
  obtain ⟨hs,h0,h1,h2,h3,hm⟩ := bands ha
  have hM : 6 < baseMass X := hm.1
  have hw : 0 ≤ X.W := Nat.cast_nonneg _
  have hb := fun i => (h i).1
  have hz : ∀ i, (C+1)*t < |decline X i| := by
    intro i
    fin_cases i
    · exact lt_of_lt_of_le (by linarith! [h0.1]) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith! [h1.1]) (le_abs_self _)
    · exact lt_of_lt_of_le (by linarith!) (neg_le_abs _)
    exact lt_of_lt_of_le (by linarith! [h3.1]) (le_abs_self _)
  have he : err X C 1 ≤ 3*C+2 := by
    rw [err,one_mul]
    have h₁ := (div_le_iff₀ (show 0 < baseMass X by linarith)).mpr
      (show 8*(C+1) ≤ 2*(C+1)*baseMass X by nlinarith)
    linarith
  refine ⟨active_set hs hw ht hb hl hz,?_⟩
  exact (measured hu ht (shortfall_nonneg _ _) (by linarith) hC.le zero_le_one
    (fun i => (h i).2) (sensitivity_limit ha hα hβ) (short_bound ht hb hl)
      (by linarith)).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))

end Forecast
end RenewableSelfRevision.Recovery
