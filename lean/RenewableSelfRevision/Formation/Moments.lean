import RenewableSelfRevision.Formation.Correct
import RenewableSelfRevision.Multiplier.Covariance
import RenewableSelfRevision.Sensitivity.Covariance

open RenewableSelfRevision.Perron RenewableSelfRevision.Markov RenewableSelfRevision.Markov.Law RenewableSelfRevision.Sensitivity Finset
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] (s : Supply) (Q : Law S A) (o : S)
  (J : S → A → ℝ)

def variance (fresh : Bool) :=
  if fresh then s.d^2 * (s.d*covariance J J o Q + s.d*(1-s.d)*mean J o Q ^2) +
      s.d^2*(1-s.d)*mean J o Q
  else s.d*covariance J J o Q + s.d*(1-s.d)*mean J o Q ^2

def moment (f : S → Letter A → ℝ) :=
  ∑ i, (s.period Q).weight o i * ∑ x, (s.period Q).p i x * f i x

theorem decompose (f : S → Letter A → ℝ) (W X Y Z : ℝ)
    (h : ∀ i a, s.d^2 * f i (true,true,a) + s.d*(1-s.d)*f i (true,false,a)
      + (1-s.d)*s.d*f i (false,true,a) + (1-s.d)^2*f i (false,false,a)
      = W + X*J i a + Y*innovation J o Q i a +
          Z*(innovation J o Q i a * innovation J o Q i a)) :
    s.moment Q o f = W + X*mean J o Q + Z*covariance J J o Q := by
  have he (i : S) : ∑ a, Q.p i a * innovation J o Q i a = 0 :=
    congrFun (innovation_row J o Q) i
  have hs (i : S) :
      ∑ x, (s.period Q).p i x * f i x =
        W + X*Q.row J i + Z*Q.row (fun j a => innovation J o Q j a * innovation J o Q j a) i := by
    rw [s.flag_sum]
    simp only [h, mul_add,sum_add_distrib,← sum_mul,Q.total,one_mul,row,smul_eq_mul]
    simp only [mul_left_comm (Q.p i _) X,mul_left_comm (Q.p i _) Y,
      mul_left_comm (Q.p i _) Z, ← mul_sum,he,mul_zero,add_zero]
  unfold moment
  simp only [hs,s.period_weight,mul_add,sum_add_distrib,← sum_mul,Q.weight_sum,one_mul]
  simp only [Sensitivity.mean,covariance,mean_weight,mul_left_comm (Q.weight o _) X,
    mul_left_comm (Q.weight o _) Z, ← mul_sum]

theorem use_variance (fresh : Bool) :
    Joint.covariance (s.period Q) o (s.driver Q o J fresh) (bill ()) (bill ()) = 2*s.d*(1-s.d) := by
  rw [Joint.covariance_eval]
  simp only [(s.bill_correct Q o J fresh).2]
  have h := s.decompose Q o J (fun i x => netUse i x * netUse i x) (2*s.d*(1-s.d)) 0 0 0
    (by intro i a; simp [netUse,flag]; ring)
  simpa only [zero_mul,add_zero] using h

theorem use_cov (fresh : Bool) :
    Joint.covariance (s.period Q) o (s.driver Q o J fresh) read (bill ()) =
      if fresh then 0 else s.d*(1-s.d)*mean J o Q := by
  rw [Joint.covariance_eval]
  simp only [(s.bill_correct Q o J fresh).2,(s.read_correct Q o J fresh).2]
  let c := s.d*(1-s.d)
  have he := s.decompose Q o J (fun i x => s.shift Q o J fresh i x * netUse i x)
    ((if fresh then s.d*c else c)*mean J o Q) (if fresh then -(s.d*c) else 0) (if fresh then s.d*c else c) 0
    (by
      intro i a
      cases fresh <;> simp [netUse,flag,shift,event,period,rate,gain,c,innovation] <;> ring)
  exact he.trans (by cases fresh <;> simp [c])

end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation.Supply
variable {S A : Type*} [Fintype A] [Fintype S] (s : Supply) (Q : Law S A) (o : S)
  (J : S → A → ℝ)

theorem mark_variance (fresh : Bool) (hj : ∀ i a, J i a = 0 ∨ J i a = 1) :
    Joint.covariance (s.period Q) o (s.driver Q o J fresh) read read =
      s.variance Q o J fresh := by
  rw [Joint.covariance_eval]
  simp only [(s.read_correct Q o J fresh).2]
  let c := s.d*(1-s.d)
  let t := if fresh then s.d^2 else 1
  have he := s.decompose Q o J (fun i x => s.shift Q o J fresh i x * s.shift Q o J fresh i x)
    (t*c*mean J o Q^2) (if fresh then s.d*c else 0)
    (2*t*c*mean J o Q) (t*s.d)
    (by
      intro i a
      rcases hj i a with h|h <;> cases fresh <;>
        simp only [shift,event,period,rate,flag,gain,innovation,h,ite_true,
          Bool.false_eq_true,if_false,c,t] <;> ring)
  exact he.trans (by cases fresh <;> simp [variance,c,t] <;> ring)

theorem marked (hj : ∀ i a, J i a = 0 ∨ J i a = 1)
    (hm : ∃ i a, 0 < Q.p i a ∧ J i a = 1) :
    0 < mean J o Q ∧ 0 ≤ covariance J J o Q := by
  obtain ⟨i,a,hp,ha⟩ := hm
  have h (j : S) (x : A) : 0 ≤ Q.p j x * J j x :=
    mul_nonneg (Q.nn _ _) (by rcases hj j x with h|h <;> simp [h])
  constructor
  · apply Q.mean_strict o (fun j => sum_nonneg fun x _ => h j x) i
    exact lt_of_lt_of_le (b := Q.p i a * J i a) (by rwa [ha,mul_one])
      (single_le_sum (f := fun x => Q.p i x * J i x) (fun x _ => h i x) (mem_univ _))
  rw [covariance,mean_weight]
  exact sum_nonneg fun j _ => mul_nonneg (Q.weight_pos o _).le (sum_nonneg fun x _ =>
    mul_nonneg (Q.nn j x) (mul_self_nonneg _))

theorem variance_pos (fresh : Bool) (hm : 0 < mean J o Q) (hv : 0 ≤ covariance J J o Q) :
    0 < s.variance Q o J fresh := by
  have hd := s.dpos
  have hd' := sub_pos.mpr s.d_range.2
  unfold variance
  split <;> positivity

theorem powered_mean [Nonempty S] (P : Block S A) :
    mean J o P.eigen.law =
      P.eigen.left o (fun i => ∑ a, P.p i a * J i a * P.eigen.v (P.dest i a)) /
        P.eigen.root := by
  rw [Sensitivity.mean,mean_weight,Block.Eigen.left_apply,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [row,mul_sum,mul_sum,Finset.sum_div]
  exact sum_congr rfl fun a _ => by
    simp only [Block.Eigen.law,Block.Eigen.q,smul_eq_mul]
    ring

end RenewableSelfRevision.Formation.Supply
