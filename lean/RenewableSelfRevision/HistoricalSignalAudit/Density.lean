import RenewableSelfRevision.HistoricalSignalAudit.Brownian
import Mathlib.Algebra.Order.ToIntervalMod

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Circle
open ProbabilityTheory Real Filter Topology Set
open scoped NNReal Classical

variable {p R : ℝ} {v : ℝ≥0}

def heat (p : ℝ) (v : ℝ≥0) (x : ℝ) :=
  ∑' n : ℤ, gaussianPDFReal 0 v (x+n*p)

def major (p : ℝ) (v : ℝ≥0) (R : ℝ) (n : ℤ) :=
  (√(2*π*v))⁻¹ * exp (R^2/(2*v)) * exp (|(n:ℝ)| * (-p^2/(4*v)))

theorem tails (hp : 0 < p) (hv : 0 < v) (R : ℝ) : Summable (major p v R) := by
  have he := (summable_exp_nat_mul_iff.mpr (show -p^2/(4*v) < (0:ℝ) by
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) (by positivity))).mul_left
      ((√(2*π*v))⁻¹ * exp (R^2/(2*v)))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [major] using he

theorem dominate (p : ℝ) (hv : 0 < v) (n : ℤ) (x : ℝ) (hx : |x| ≤ R) :
    ‖gaussianPDFReal 0 v (x+n*p)‖ ≤ major p v R n := by
  rw [Real.norm_eq_abs,abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),gaussianPDFReal,
    major,mul_assoc (√(2*π*v))⁻¹,←exp_add,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  have hi : |(n:ℝ)| ≤ (n:ℝ)^2 := by
    by_cases hn : n=0
    · simp [hn]
    have h : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith [sq_abs (n:ℝ)]
  have he : x^2 ≤ R^2 := by nlinarith [sq_abs x,abs_nonneg x]
  field_simp
  nlinarith [sq_nonneg (2*x+n*p),mul_le_mul_of_nonneg_right hi (sq_nonneg p)]

theorem series (hp : 0 < p) (hv : 0 < v) (x : ℝ) :
    Summable (fun n : ℤ => gaussianPDFReal 0 v (x+n*p)) :=
  .of_norm_bounded (tails hp hv |x|) fun n => dominate p hv n x le_rfl

theorem continuous_box (hp : 0 < p) (hv : 0 < v) (R : ℝ) :
    ContinuousOn (heat p v) (Icc (-R) R) := by
  apply continuousOn_tsum (f:=fun (n : ℤ) x => gaussianPDFReal 0 v (x+n*p))
    (fun n => ?_) (tails hp hv R) (fun n x hx => dominate p hv n x (abs_le.mpr hx))
  unfold gaussianPDFReal
  fun_prop

theorem continuous_heat (hp : 0 < p) (hv : 0 < v) : Continuous (heat p v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (continuous_box hp hv (|x|+1)).continuousAt
    (Icc_mem_nhds (by linarith [neg_abs_le x]) (by linarith [le_abs_self x]))

theorem periodic (p : ℝ) (v : ℝ≥0) (x : ℝ) (m : ℤ) :
    heat p v (x+m • p) = heat p v x := by
  unfold heat
  rw [←Equiv.tsum_eq (Equiv.addLeft m) (fun n : ℤ => gaussianPDFReal 0 v (x+n*p))]
  apply tsum_congr
  intro n
  congr 1
  simp [zsmul_eq_mul]
  ring

def bottom (p : ℝ) (v : ℝ≥0) := gaussianPDFReal 0 v (p/2)

theorem lower (hp : 0 < p) (hv : 0 < v) (x : ℝ) : bottom p v ≤ heat p v x := by
  let y := toIcoMod hp (-(p/2)) x
  have hy : |y| ≤ p/2 := by
    have hh := toIcoMod_mem_Ico hp (-(p/2)) x
    exact abs_le.mpr ⟨hh.1,by unfold y;linarith [hh.2]⟩
  have he : heat p v y = heat p v x := by
    have he := periodic p v y (toIcoDiv hp (-(p/2)) x)
    unfold y at *
    rwa [toIcoMod_add_toIcoDiv_zsmul,eq_comm] at he
  rw [←he]
  refine le_trans ?_ ((series hp hv y).le_tsum 0 fun n _ => gaussianPDFReal_nonneg _ _ _)
  simp only [Int.cast_zero,zero_mul,add_zero,bottom,gaussianPDFReal,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_abs y,abs_nonneg y]

theorem minimum (hp : 0 < p) (hv : 0 < v) :
    ∃ c : ℝ,0 < c ∧ bottom p v ≤ c ∧ IsLeast (Set.range (heat p v)) c := by
  obtain ⟨z,hz,h⟩ := (isCompact_Icc (a:=0) (b:=p)).exists_isMinOn
    ⟨0,left_mem_Icc.mpr hp.le⟩ (continuous_heat hp hv).continuousOn
  have hl := lower hp hv z
  refine ⟨_,(gaussianPDFReal_pos _ _ _ hv.ne').trans_le hl,hl,mem_range_self z,?_⟩
  rintro _ ⟨x,rfl⟩
  let y := toIcoMod hp 0 x
  have he := periodic p v y (toIcoDiv hp 0 x)
  unfold y at he
  rw [toIcoMod_add_toIcoDiv_zsmul] at he
  rw [he]
  exact h (Ico_subset_Icc_self (toIcoMod_mem_Ico' hp x))

end RenewableSelfRevision.HistoricalSignalAudit.Circle
