import RenewableSelfRevision.Forcing.Moment

noncomputable section
namespace RenewableSelfRevision.Forcing
open Real Finset Markov Markov.Law Perron Perron.Block Reversal Sensitivity

variable {a p q s : ℝ}

theorem dual (hp : 0 < p) (hq : 0 < q) (hl : s = log (p/q)) (he : |s| = a) :
    2*bias a*(p*s) = a*(p-q)+a*bias a^2*(p+q) := by
  have hh : (p+q)*bias s = p-q := by rw [hl,ratio_bias hp hq]
  rcases abs_choice s with h|h
  · rw [← h,he] at hh ⊢
    linear_combination a*(1-bias a)*hh
  have hz : s = -a := by linarith
  rw [hz,show bias (-a) = -bias a by simp [bias,neg_div]] at hh
  rw [hz]
  linear_combination a*(1+bias a)*hh

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] {M : Block S A}
  {r : Match M M} (o : S)

theorem conditional (ha : 0 < a) (hc : ∀ i x, 0 < M.p i x → |r.likelihood o i x| = a) :
    M.eigen.law.row (r.likelihood o) = fun _ => price a := by
  funext i
  have he (x : A) : 2*bias a*(M.eigen.q i x*r.likelihood o i x) =
      a*(M.eigen.q i x-r.back o i x) + a*bias a^2*(M.eigen.q i x+r.back o i x) := by
    by_cases h : 0 < M.p i x
    · exact dual ((M.eigen.q_pos _ _).mpr h) ((r.back_pos o _ _).mpr h) rfl (hc _ _ h)
    have hz := le_antisymm (le_of_not_gt (mt (M.eigen.q_pos _ _).mp h)) (M.eigen.q_nonneg i x)
    have hu := le_antisymm (le_of_not_gt (mt (r.back_pos o i x).mp h)) (r.back_nn o i x)
    simp [hz,hu]
  apply (mul_right_inj' (show 2*bias a ≠ 0 from (mul_pos two_pos (bias_pos ha)).ne')).mp
  change 2*bias a*(∑ x, M.eigen.q i x * r.likelihood o i x) = _
  rw [mul_sum]
  simp only [he,sum_add_distrib,←mul_sum,sum_sub_distrib,M.eigen.q_total,r.back_total]
  unfold price
  ring

theorem attained (ha : 0 < a) (hc : ∀ i x, 0 < M.p i x → |r.likelihood o i x| = a) :
    covariance (r.likelihood o) (r.likelihood o) o M.eigen.law = a^2 / cosh (a/2)^2 := by
  let Q := M.eigen.law
  let j := r.likelihood o
  let m := price a
  have hj : Q.row j = fun _ => m := conditional o ha hc
  have hh : Q.anchor o (fun _ => m) = (fun _ => m) := by
    funext i
    rw [anchor_eq,const_avg]
    ring
  have hc' : solution j o Q = fun _ => m := by
    unfold solution
    rw [hj,←hh,Q.solve_left,hh]
  have hk (i : S) (x : A) : innovation j o Q i x = j i x - m := by
    rw [innovation,hc',Sensitivity.mean,hj,Q.mean_constant]
    ring
  have he : Q.row (fun i x => innovation j o Q i x * innovation j o Q i x) =
      fun _ => a^2 - m^2 := by
    funext i
    have hu (x : A) : Q.p i x * ((j i x - m)*(j i x - m)) =
        Q.p i x * (a^2 + m^2) - 2*m*(Q.p i x * j i x) := by
      by_cases hp : 0 < Q.p i x
      · have ht : (j i x)^2 = a^2 := by
          rw [←sq_abs,show |j i x| = a from hc i x ((M.eigen.q_pos i x).mp hp)]
        linear_combination Q.p i x * ht
      simp [le_antisymm (le_of_not_gt hp) (Q.nn _ _)]
    simp only [row,hk,smul_eq_mul,hu,sum_sub_distrib,←sum_mul,←mul_sum,Q.total]
    change 1 * _ - 2*m*Q.row j i = _
    rw [hj]
    ring
  change Q.mean o _ = _
  rw [he,Q.mean_constant]
  dsimp only [m,price,bias]
  rw [tanh_eq_sinh_div_cosh]
  have := cosh_pos (a/2)
  field_simp
  linear_combination cosh_sq_sub_sinh_sq (a/2)

end RenewableSelfRevision.Forcing
