import RenewableSelfRevision.Latches.Weights
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
variable {S : Type*} [Fintype S] {p : Rates} {α β C t M : ℝ}

def err (p : Rates) (C M : ℝ) := C + M * (8*(C+1)/baseMass p)

theorem measured {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (ht : 0 < t)
    {q J : Fin 4 → ℝ} (hq : ∀ i, 0 ≤ q i) (hp : 0 < baseMass p)
    (hc : 0 ≤ C) (hM : 0 ≤ M) (hj : ∀ i, |J i - t*sensitivity p α β i| ≤ C*t^2)
    (hm : ∀ i, |sensitivity p α β i| ≤ M)
    (hδ : ∑ i, |t*coeff p i - q i| ≤ 4*((C+1)*t^2))
    (hs : 4*(C+1)*t < baseMass p) :
    |gradient (weights u q) J - t*(u/baseMass p*leadingGradient p α β)| ≤ err p C M*t^2 := by
  obtain ⟨hl,hh⟩ := total_error hu ht hq hp hδ hs
  have hw (i : Fin 4) : 0 ≤ weights u q i := div_nonneg (mul_nonneg hu.1 (hq i)) hl.le
  have h₁ := weighted hc hw ((sum_weights u q hl).trans_le hu.2) hj
  let a := sensitivity p α β
  have h₂ : |gradient (weights u q) a - gradient (weights u (coeff p)) a| ≤
      M*(8*(C+1)/baseMass p*t) := by
    rw [gradient,gradient,neg_sub_neg,←Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left hh hM)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [←sub_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hm i) (abs_nonneg _)
  rw [weighted_value u (coeff p)] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ ht.le
  rw [←abs_of_pos ht,←abs_mul,mul_sub,abs_of_pos ht] at h₃
  apply (abs_sub_le _ (t * gradient (weights u q) a) _).trans
  exact (add_le_add h₁ h₃).trans_eq (by unfold err; ring)

theorem fixed_lower {u m Ww Wd WU A T : ℝ} (hu : m ≤ u) (hm : 0 < m)
    (hf : Urgent p) (hW : 0 ≤ p.W)
    (hw : Ww ≤ decline p 0) (hd : Wd ≤ decline p 3) (hu' : decline p 0 ≤ WU)
    (ha : baseMass p ≤ A) (ht : 0 < T) (hb : T ≤ |β|)
    (hg : 0 < Wd/2 - WU*p.b2/(p.W+2)) :
    m*Ww*p.b1/(A*(p.W+2)) ≤ u/baseMass p * leadingGradient p 1 0 ∧
    m*T/A*(Wd/2 - WU*p.b2/(p.W+2)) ≤ |u/baseMass p * leadingGradient p 0 β| := by
  obtain ⟨h0,_,_,h2,h3⟩ := urgent_coefficients hf hW
  have hm' := mass_pos hf hW
  have ha' := hm'.trans_le ha
  have hW' : 0 < p.W+2 := by linarith
  have hmu : m/A ≤ u/baseMass p :=
    (div_le_div_of_nonneg_left hm.le hm' ha).trans (div_le_div_of_nonneg_right hu hm'.le)
  have he := mul_le_mul_of_nonneg_right hu' hf.debit2.le
  have hn := div_le_div_of_nonneg_right he hW'.le
  have hv : Wd/2-WU*p.b2/(p.W+2) ≤ decline p 3/2 - decline p 0*p.b2/(p.W+2) := by linarith
  rw [leadingGradient,leadingGradient,measured_first_coefficient,measured_second_coefficient,
    max_eq_right h0.le,max_eq_left h2.le,max_eq_right h3.le,zero_div,sub_zero]
  constructor
  · have hh := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hw (div_pos hm ha').le).trans
        (mul_le_mul_of_nonneg_right hmu h0.le)) hf.debit1.le
    convert div_le_div_of_nonneg_right hh hW'.le using 1 <;> simp only [div_eq_mul_inv,mul_inv_rev] <;> ring
  rw [abs_mul,abs_of_nonneg ((div_pos (hm.trans_le hu) hm').le),abs_mul,
      abs_of_neg (by linarith : decline p 0*p.b2/(p.W+2)-decline p 3/2 < 0),neg_sub,
      ←mul_assoc,show m*T/A = m/A*T by ring]
  exact mul_le_mul (mul_le_mul hmu hb ht.le (div_pos (hm.trans_le hu) hm').le) hv hg.le
    (mul_nonneg (div_pos (hm.trans_le hu) hm').le (abs_nonneg _))

theorem preserve {x a b G e : ℝ} (hg : 0 < G) (ht : 0 < t) (ha : G ≤ |a|)
    (he : |x - t*a| ≤ e*t^2) (hw : e*t < G/2)
    (hb : |b-x| ≤ G*t/4) : G*t/2 < |x| ∧ 0 < (t*a)*x ∧ 0 < x*b := by
  have hv : G*t ≤ |t*a| := by
    rw [abs_mul,abs_of_pos ht,mul_comm]
    exact mul_le_mul_of_nonneg_left ha ht.le
  have hy : e*t^2 < G*t/2 := by linarith [mul_lt_mul_of_pos_right hw ht]
  have hz : G*t/2 < |x| := by
    linarith [(abs_le.mp ((abs_abs_sub_abs_le_abs_sub x (t*a)).trans he)).1]
  refine ⟨hz,?_,?_⟩
  · rcases stored_sign he (by linarith [mul_pos hg ht]) with h|h
    · exact mul_pos h.1 h.2
    exact mul_pos_of_neg_of_neg h.1 h.2
  rcases stored_sign hb (by linarith [mul_pos hg ht]) with h|h
  · exact mul_pos h.1 h.2
  exact mul_pos_of_neg_of_neg h.1 h.2

end RenewableSelfRevision.Latches
