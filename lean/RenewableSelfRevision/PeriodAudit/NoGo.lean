import RenewableSelfRevision.PeriodAudit.Compete
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

def divided (a b t : ℝ) :=
  if a = b then t*exp (a*t) else (exp (a*t)-exp (b*t))/(a-b)

def tri (k h p q t : ℝ) : M :=
  let u := divided (k+h) (k-h) t
  !![exp ((k+h)*t),q*u;p*u,exp ((k-h)*t)]

theorem scalar (a t : ℝ) : HasDerivAt (fun s => exp (a*s)) (a*exp (a*t)) t := by
  simpa only [mul_one,mul_comm (exp (a*t))] using ((hasDerivAt_id' t).const_mul a).exp

theorem divided_flow (a b t : ℝ) :
    HasDerivAt (divided a b) (a * divided a b t + exp (b*t)) t ∧
    HasDerivAt (divided a b) (b * divided a b t + exp (a*t)) t := by
  unfold divided
  by_cases h : a = b
  · subst b
    simp only [if_true,and_self]
    convert (hasDerivAt_id' t).mul (scalar a t) using 1
    ring
  simp only [if_neg h]
  have hx := sub_ne_zero.mpr h
  have he := ((scalar a t).sub (scalar b t)).div_const (a-b)
  constructor <;> convert he using 1 <;> first | rfl | (field_simp; ring)

theorem triangular (k h p q t : ℝ) (hz : p*q = 0) (x : V) :
    tri k h p q 0 = 1 ∧ HasDerivAt (fun s => tri k h p q s *ᵥ x)
      ((Driver.mk k h p q).gen *ᵥ tri k h p q t *ᵥ x) t := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [tri,divided]
  apply hasDerivAt_pi.mpr
  intro i
  have hd := divided_flow (k+h) (k-h) t
  rcases show i = 0 ∨ i = 1 by omega with rfl|rfl
  · have ht := ((scalar (k+h) t).mul_const (x 0)).add ((hd.1.const_mul q).mul_const (x 1))
    simp [tri,mulVec,dotProduct,Fin.sum_univ_two,Driver.gen]
    convert ht using 1
    rcases mul_eq_zero.mp hz with e|e <;> rw [e] <;> ring
  have ht := ((hd.2.const_mul p).mul_const (x 0)).add ((scalar (k-h) t).mul_const (x 1))
  simp [tri,mulVec,dotProduct,Fin.sum_univ_two,Driver.gen]
  convert ht using 1
  rcases mul_eq_zero.mp hz with e|e <;> rw [e] <;> ring

theorem upper_tri {a b k h p q H : ℝ} (hz : p*q = 0)
    (hu : k+h+(a+b)<0) (hv : k-h+(a-b)<0) (hH : 0 < H) :
    let U := tri a b p q H * tri k h p q H
    large U < 1 := by
  let U := tri a b p q H * tri k h p q H
  have he : U 0 0 = exp ((k+h+(a+b))*H) ∧ U 1 1 = exp ((k-h+(a-b))*H) ∧
      U 0 1 * U 1 0 = 0 := by
    simp only [U,Matrix.mul_apply,Fin.sum_univ_two]
    rcases mul_eq_zero.mp hz with e|e <;>
      simp [tri,e,mul_add,exp_add,mul_comm,mul_left_comm,mul_assoc]
  change large U < 1
  rw [large,sep,he.2.2,mul_zero,add_zero,sqrt_sq_eq_abs]
  have hx : U 0 0 < 1 := he.1.trans_lt (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hu hH))
  have hy : U 1 1 < 1 := he.2.1.trans_lt (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hv hH))
  rcases le_total (U 0 0) (U 1 1) with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)]; linarith
  rw [abs_of_nonneg (sub_nonneg.mpr e)]; linarith

end RenewableSelfRevision.PeriodAudit
