import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import RenewableSelfRevision.HistoricalFormation.Rank

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation
open Real Set Finset

theorem trend {f g : ℝ → ℝ} {a L : ℝ} (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t)
    (hl : ∀ t ∈ Icc (0:ℝ) 1, a - L*t ≤ g t) :
    a - L/2 ≤ f 1 - f 0 := by
  let F (t : ℝ) := f t - a*t + L/2*t^2
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (g t-a+L*t) t := by
    have hu := ((hd t ht).sub ((hasDerivAt_id' t).const_mul a)).add
      (((hasDerivAt_id' t).pow 2).const_mul (L/2))
    simpa [F,show L/2*(2*t) = L*t by ring] using hu
  have hm : MonotoneOn F (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun x hx => (he x hx).continuousAt.continuousWithinAt)
      (fun x hx => (he x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
    linarith [hl x (interior_subset hx)]
  have hh := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [F] at hh
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem smooth {x u : E} {f : E → ℝ} {A : ℝ → E →L[ℝ] ℝ} {L : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt f (A t) (x+t • u))
    (hl : ∀ t ∈ Icc (0:ℝ) 1, ‖A t-A 0‖ ≤ L*‖t • u‖) :
    |f (x+u)-f x - A 0 u| ≤ L*‖u‖^2/2 := by
  let F (t : ℝ) := f (x+t • u)
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (A t u) t := by
    have hu := ((hasDerivAt_id' t).smul_const u).const_add x
    rw [one_smul] at hu
    exact (hd t ht).comp_hasDerivAt t hu
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      |A t u - A 0 u| ≤ (L*‖u‖^2)*t := by
    have hu := (A t-A 0).le_of_opNorm_le (hl t ht) u
    rw [ContinuousLinearMap.sub_apply,norm_smul,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg ht.1] at hu
    linarith
  have ma := trend (L:=L*‖u‖^2) (a:=A 0 u) he
    (fun t ht => by linarith [(abs_le.mp (hp t ht)).1])
  have mb := trend (L:=L*‖u‖^2) (a:=-A 0 u) (fun t ht => (he t ht).neg)
    (fun t ht => by linarith [(abs_le.mp (hp t ht)).2])
  simp [F] at ma mb
  rw [abs_le]
  constructor <;> linarith

variable {I J : Type*} [Fintype I] [Fintype J]
theorem entries {r : ℝ} (hr : 0 ≤ r) (M : I → J → ℝ)
    (A : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I)
    (hA : ∀ x i, A x i = ∑ j, M i j * x j)
    (h : ∀ i j, |M i j| ≤ r) :
    ‖A‖ ≤ √((Fintype.card I:ℝ)*Fintype.card J)*r := by
  refine A.opNorm_le_bound (by positivity) (fun x => ?_)
  have hu (i : I) : ‖A x i‖^2 ≤ (Fintype.card J:ℝ)*r^2*‖x‖^2 := by
    rw [Real.norm_eq_abs,sq_abs,hA]
    apply (sum_mul_sq_le_sq_mul_sq univ (M i) (fun j => x j)).trans
    have hh : ∑ j, M i j ^ 2 ≤ ∑ _ : J, r^2 := by
      apply sum_le_sum
      intro j _
      rw [← sq_abs]
      gcongr
      exact h i j
    simp [nsmul_eq_mul] at hh
    have hx : ∑ j, x j ^ 2 = ‖x‖^2 := by
      simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
    rw [hx]
    gcongr
  have ha := sum_le_sum (s:=univ) (fun i _ => hu i)
  rw [← EuclideanSpace.norm_sq_eq,sum_const,card_univ,nsmul_eq_mul] at ha
  have hx : ‖A x‖^2 ≤ (√((Fintype.card I:ℝ)*Fintype.card J)*r*‖x‖)^2 := by
    rw [mul_pow,mul_pow, sq_sqrt (by positivity)]
    linarith
  exact le_of_sq_le_sq hx (by positivity)

end RenewableSelfRevision.HistoricalFormation
