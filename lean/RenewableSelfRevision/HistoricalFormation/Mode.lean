import RenewableSelfRevision.HistoricalFormation.Period

noncomputable section
namespace RenewableSelfRevision.HistoricalFormation.Floquet
open Real Matrix
open scoped Matrix.Norms.Operator

variable {a b c d r t : ℝ} {x y : ℕ → ℝ}

theorem diagonal (hb : 0 < b) (hc : 0 < c) (h : t < r)
    (hu : r+t = a+d) (hv : r*t = a*d-b*c) :
    t < a ∧ t < d ∧ a < r ∧ d < r := by
  have ha : (r-a)*(a-t) = b*c := by
    linarith [congrArg (fun z => z*a) hu]
  have hs : 0 < (r-a)*(a-t) := ha.symm ▸ mul_pos hb hc
  rcases (mul_pos_iff.mp hs) with p|p
  · exact ⟨by linarith [p.2],by linarith [p.1],by linarith [p.1],by linarith [p.2]⟩
  linarith [p.1,p.2]

theorem leading (hb : 0 < b) (hc : 0 < c) (h : t < r)
    (hu : r+t = a+d) (hv : r*t = a*d-b*c)
    {u v : ℝ} (hx : 0 ≤ u) (hy : 0 ≤ v) (hw : 0 < u+v) :
    0 < (a*u+b*v-t*u)/(r-t) := by
  have hl := (diagonal hb hc h hu hv).1
  apply div_pos _ (sub_pos.mpr h)
  rcases eq_or_lt_of_le hx with e|e
  · linarith [mul_pos hb (show 0 < v by linarith),congrArg (fun z => a*z) e,
       congrArg (fun z => t*z) e]
  linarith [mul_lt_mul_of_pos_right hl e,mul_nonneg hb.le hy]

theorem decomposition (h : t < r) (hu : r+t = a+d) (hv : r*t = a*d-b*c)
    (hx : ∀ i, x (i+1) = a*x i + b*y i) (hy : ∀ i, y (i+1) = c*x i + d*y i) (n : ℕ) :
    let A := (x 1 - t*x 0)/(r-t)
    x n = r^n * A + t^n * (x 0-A) := by
  let A := (x 1 - t*x 0)/(r-t)
  have he (i : ℕ) : x (i+2) = (r+t)*x (i+1)-r*t*x i := by
    rw [hu,hv,hx (i+1),hx i,hy i]
    ring
  change x n = r^n * A + t^n * (x 0-A)
  induction n using Nat.twoStepInduction with
  | zero => ring
  | one =>
    unfold A
    have hh := sub_pos.mpr h
    field_simp
    ring
  | more n hn hs =>
    rw [he n,hs,hn,pow_succ,pow_succ t (n+1),pow_succ,pow_succ]
    ring

theorem positiveHalves {x : ℝ} (hc : 0 < c) (h : c^2-d^2-x^2=1) :
    0 < c+d ∧ 0 < c-d := by
  have hh : |d| < |c| := sq_lt_sq.mp (by nlinarith [sq_nonneg x])
  rw [abs_of_pos hc,abs_lt] at hh
  constructor <;> linarith [hh.1,hh.2]

theorem orderedRoots {x : ℝ} (hx : 0 < x) (h : c^2-d^2-x^2=1) (k : ℝ) :
    let M := exp k • full c d x
    let r := exp (k+2*arsinh x)
    let t := exp (k-2*arsinh x)
    0 < t ∧ t < r ∧ r+t=M.trace ∧ r*t=M.det := by
  dsimp only
  obtain ⟨hd,ht⟩ := unit h
  have hh := roots (u:=1) h
  have hi : exp (2*arsinh x)*exp (-(2*arsinh x)) = 1 := by
    rw [← exp_add, add_neg_cancel,exp_zero]
  dsimp only at hh
  refine ⟨exp_pos _,exp_lt_exp.mpr (by linarith [arsinh_pos_iff.mpr hx]),?_,?_⟩
  · rw [trace_smul,smul_eq_mul,sub_eq_add_neg,exp_add,exp_add,← mul_add]
    congr 1
    linarith
  rw [det_smul,hd,mul_one,← exp_add,show k+2*arsinh x + (k-2*arsinh x)=k+k by ring,
    exp_add, Fintype.card_fin,pow_two]

theorem perUnit {H q h : ℝ} (m : ℝ) (hH : 0 < H) :
    log (exp (2*(m-q)*H+2*arsinh (q/R h q*sinh (R h q*H)))) / (2*H) = growth m h q H := by
  rw [log_exp,growth,f]
  field_simp

end RenewableSelfRevision.HistoricalFormation.Floquet
