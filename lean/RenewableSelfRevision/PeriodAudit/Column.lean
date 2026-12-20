import RenewableSelfRevision.PeriodAudit.NoGo
noncomputable section
namespace RenewableSelfRevision.PeriodAudit
open HistoricalFormation.Floquet Real Filter Topology Matrix Set
open scoped Matrix.Norms.Operator

variable {h q m t : ℝ}

theorem gap (hh : 0 < h) (hq : 0 < q) :
    h < R h q ∧ R h q < h+q := by
  have he : (R h q)^2=h^2+q^2 := sq_sqrt (by positivity)
  have he' := (radius hh hq).1
  constructor <;> nlinarith

theorem upper_growth (m : ℝ) (hh : 0 < h) (hq : 0 < q) (ht : 0 < t) :
    growth m h q t < m+h := by
  linarith [(growthBand hh hq m ht).2,(gap hh hq).2]

def transfer (m h q t : ℝ) := (Driver.mk (m-q) h q q).time t
def weight (m h q t : ℝ) := 2*exp (-(R h q*t))/exp ((m-q)*t)
def rayHalf (h q : ℝ) : M :=
  !![1+h/R h q,q/R h q;q/R h q,1-h/R h q]

theorem projected (m h q t : ℝ) :
    weight m h q t • transfer m h q t =
      rayHalf h q + exp (-(2*R h q*t)) • ((2:ℝ) • (1:M) - rayHalf h q) := by
  rw [weight,transfer,symm_time,smul_smul,div_mul_cancel₀ _ (exp_pos _).ne',
    show -(2*R h q*t) = -(R h q*t) + -(R h q*t) by ring,exp_add]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rayHalf,half,cosh_eq,sinh_eq,exp_neg] <;>
    field_simp <;> ring

theorem column (m : ℝ) (hh : 0 < h) (hq : 0 < q) (i j : Fin 2) :
    Tendsto (fun t => weight m h q t * transfer m h q t i j)
      atTop (𝓝 (rayHalf h q i j)) := by
  have hr := hq.trans (radius hh hq).1
  have hz : Tendsto (fun t => exp (-(2*R h q*t))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop
      (show 0 < 2*R h q by positivity)))
  have he := (hz.mul_const (((2:ℝ) • (1:M) - rayHalf h q) i j)).const_add (rayHalf h q i j)
  rw [zero_mul,add_zero] at he
  refine he.congr (fun t => ?_)
  exact congrArg (fun U : M => U i j) (projected m h q t).symm

theorem ratio_column (m : ℝ) (hh : 0 < h) (hq : 0 < q) (j : Fin 2) :
    Tendsto (fun t => transfer m h q t 0 j / transfer m h q t 1 j) atTop
      (𝓝 ((R h q+h)/q)) := by
  have hr := hq.trans (radius hh hq).1
  have hl := (gap hh hq).1
  have hd : 0 < rayHalf h q 1 j := by
    fin_cases j
    · exact div_pos hq hr
    exact sub_pos.mpr ((div_lt_one hr).mpr hl)
  have ha := (column m hh hq 0 j).div (column m hh hq 1 j) hd.ne'
  have he : rayHalf h q 0 j / rayHalf h q 1 j = (R h q+h)/q := by
    rw [div_eq_div_iff hd.ne' hq.ne']
    have hR : (R h q)^2=h^2+q^2 := sq_sqrt (by positivity)
    fin_cases j <;> simp [rayHalf] <;> field_simp
    nlinarith
  rw [he] at ha
  exact ha.congr fun t => mul_div_mul_left _ _ (by unfold weight; positivity)

end RenewableSelfRevision.PeriodAudit
