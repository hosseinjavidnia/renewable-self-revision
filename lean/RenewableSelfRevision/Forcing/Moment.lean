import RenewableSelfRevision.Forcing.Compare

noncomputable section
namespace RenewableSelfRevision.Forcing
open Real Finset Markov Markov.Law Perron Perron.Block Reversal Sensitivity

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] {M : Block S A}
  {a : ℝ} {r : Match M M} (o : S)

theorem weighted (f : S → A → ℝ) :
    ∑ i, ∑ x, mass M o i x * f i x = M.localMean f o := by
  simp only [localMean,mean_weight,mass,row,mul_sum,mul_assoc]
  rfl

theorem unit : ∑ i, ∑ x, mass M o i x = 1 := by
  simp only [mass,←mul_sum,M.eigen.q_total,mul_one,M.eigen.law.weight_sum]

theorem average (hs : r.KL o = price a) :
    ∑ i, ∑ x, test r o a i x =
      bias a^2 * (covariance (r.likelihood o) (r.likelihood o) o M.eigen.law -
        a^2 / cosh (a/2)^2) := by
  let j := r.likelihood o
  let k := innovation j o M.eigen.law
  let s := price a
  let d := bias a
  have he : ∀ i x, test r o a i x =
      d^2 * (mass M o i x * (k i x * k i x)) +
      (2*d^2*s-2*s) * (mass M o i x * k i x) +
      (a^2/slope a) * (mass M o i x * j i x) +
      (d^2*s^2-s^2-(a^2/slope a)*s) * mass M o i x := by
    intro i x
    simp only [test,current,score,k,j,hs,s,d]
    ring
  have hk : ∑ i, ∑ x, mass M o i x * k i x = 0 := by
    rw [weighted,localMean,show M.eigen.law.row k = 0 from innovation_row _ _ _,map_zero]
  have hj : ∑ i, ∑ x, mass M o i x * j i x = s := (weighted o j).trans hs
  have hv : ∑ i, ∑ x, mass M o i x * (k i x * k i x) =
      covariance j j o M.eigen.law := weighted o _
  have hid : d^2 + 1 / cosh (a/2)^2 = 1 := by
    have := cosh_pos (a/2)
    rw [show d = sinh (a/2)/cosh (a/2) from tanh_eq_sinh_div_cosh _]
    field_simp
    linarith [cosh_sq_sub_sinh_sq (a/2)]
  simp only [he,sum_add_distrib,←mul_sum]
  rw [hk,hj,hv,unit]
  change _ = d^2 * (covariance j j o M.eigen.law - a^2/cosh (a/2)^2)
  rw [show s = a*d from rfl, div_eq_mul_one_div (a^2) (cosh (a/2)^2), eq_sub_iff_add_eq'.mpr hid]
  ring

theorem bound (hr : Swaps r) (ha : 0 < a) (hs : r.KL o = price a) :
    a^2 / cosh (a/2)^2 ≤ covariance (r.likelihood o) (r.likelihood o) o M.eigen.law ∧
    (covariance (r.likelihood o) (r.likelihood o) o M.eigen.law = a^2 / cosh (a/2)^2 →
      ∀ i x, 0 < M.p i x → |r.likelihood o i x| = a) := by
  have hh := summed o hr ha
  rw [average o hs] at hh
  refine ⟨sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (pow_pos (bias_pos ha) 2)).mp hh.1),
    fun he => hh.2 ?_⟩
  rw [he,sub_self,mul_zero]

end RenewableSelfRevision.Forcing
