import RenewableSelfRevision.Kinetic.Deadlines

noncomputable section
namespace RenewableSelfRevision.Kinetic
open Predictor Set Real Finset Filter MeasureTheory intervalIntegral
open scoped Classical Matrix Matrix.Norms.Operator NNReal Topology

variable {S : Type*} [Fintype S] {a b c d t : ℝ} {Q R : ℝ → Mat S}
    {ν η v : S → ℝ} {P U : Mat S}

def unit (v : S → ℝ) (i : S) := (v i+1)/2

omit [Fintype S] in
theorem unit_range (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) (i : S) : unit v i ∈ Icc (0:ℝ) 1 := by
  obtain ⟨hl,hh⟩ := hv i
  constructor <;> unfold unit <;> linarith

theorem unit_value (hν : Law ν) (hp : Stochastic P) (v : S → ℝ) :
    payoff ν P (unit v) = (payoff ν P v + 1)/2 := by
  have he (i) : (P *ᵥ unit v) i = ((P *ᵥ v) i + 1)/2 := by
    simp only [Matrix.mulVec,dotProduct,unit,←mul_div_assoc,mul_add,mul_one,←sum_div,
      sum_add_distrib,hp.rows]
  simp only [payoff,he,←mul_div_assoc,mul_add,mul_one,←sum_div,sum_add_distrib,hν.sum]

theorem signed_map (hp : Stochastic P) (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) (i : S) :
    |(P *ᵥ v) i| ≤ 1 := by
  rw [Matrix.mulVec,dotProduct]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans (hp.rows i).le)
  intro j _
  rw [abs_mul,abs_of_nonneg (hp.nn i j)]
  exact mul_le_of_le_one_right (hp.nn i j) (abs_le.mpr (hv j))

theorem signed_norm (hν : Law ν) (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) :
    |payoff ν P v - payoff ν U v| ≤ ‖P-U‖ := by
  rw [payoff,payoff,←sum_sub_distrib]
  have hu : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => by rw [Real.norm_eq_abs]; exact abs_le.mpr (hv i))
  have hp := (Matrix.linfty_opNorm_mulVec (P-U) v).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g:=fun i => ν i*‖P-U‖)
    (fun i _ => ?_)).trans_eq (by rw [←sum_mul,hν.sum,one_mul]))
  rw [←mul_sub,abs_mul,abs_of_nonneg (hν.nn i)]
  have he := (norm_le_pi_norm ((P-U)*ᵥv) i).trans hp
  rw [Matrix.sub_mulVec,Pi.sub_apply,Real.norm_eq_abs] at he
  exact mul_le_mul_of_nonneg_left he (hν.nn _)

theorem signed_tv (hν : Law ν) (hη : Law η) (hp : Stochastic P)
    (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) :
    |payoff ν P v - payoff η P v| ≤ 2*tv ν η := by
  have he := payoff_tv hν hη hp.subkernel (unit_range hv)
  rw [unit_value hν hp,unit_value hη hp,←sub_div,add_sub_add_right_eq_sub,
    abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  linarith

theorem signed (hν : Law ν) (hη : Law η) (hp : Stochastic P)
    (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) :
    |payoff ν P v - payoff η U v| ≤ 2*tv ν η + ‖P-U‖ :=
  (abs_sub_le _ (payoff η P v) _).trans
    (add_le_add (signed_tv hν hη hp hv) (signed_norm hη hv))

theorem stochastic_flow (h : Generator P) (ht : 0 ≤ t) : Stochastic (flow P t) := by
  let c := ‖P‖+1
  have hc : 0 < c := by unfold c; positivity
  have hp : ‖P‖ ≤ c := le_add_of_nonneg_right zero_le_one
  have he := constant ht h hc hp
  rw [sub_zero] at he
  rw [←he]
  exact stochastic _ _

theorem mask (hp : Generator P) (hu : Generator U) (hν : Law ν) (ht : 0 ≤ t)
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) :
    |payoff ν (flow P t) v - payoff ν (flow U t) v| ≤ t * ‖P-U‖ :=
  (payoff_norm hν hv).trans (Predictor.perturb hp.killed hu.killed ht)

theorem coupon (hp : Generator P) (hu : Generator U) (hν : Law ν) (hη : Law η)
    (ht : 0 ≤ t) (hv : ∀ i, v i ∈ Icc (-1:ℝ) 1) :
    |payoff ν (flow P t) v - payoff η (flow U t) v| ≤ 2*tv ν η + t * ‖P-U‖ :=
  (signed hν hη (stochastic_flow hp ht) hv).trans
    (add_le_add le_rfl (Predictor.perturb hp.killed hu.killed ht))

end RenewableSelfRevision.Kinetic
