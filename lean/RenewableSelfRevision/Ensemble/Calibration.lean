import RenewableSelfRevision.Ensemble.Bearing

open Real Set Matrix
open RenewableSelfRevision.Supply RenewableSelfRevision.Hardware.Bearing
noncomputable section
namespace RenewableSelfRevision.Ensemble.Drive
open Sparse

/-- Only the dry row is evaluated here. The fields w, a, k, γ are
unused placeholders and supply no wet probabilities to the calculation. -/
def measured : Drive where
  w := 1
  a := 1
  k := 1
  p₀ := 0.95
  γ := 0.96
  g := 0.96
  s := 0.95
  h := 0.96
  l := 0.04
  p := 0.95
  u := 0.5
  q := 0.6
  hw := by norm_num
  ha := by norm_num
  hk := by norm_num
  hp₀ := by norm_num
  hγ := by norm_num
  hg := by norm_num
  hs := by norm_num
  hh := by norm_num
  hl := by norm_num
  hp := by norm_num
  hu := by norm_num
  hq := by norm_num
  hg' := by norm_num
  hs' := by norm_num
  hh' := by norm_num
  hw' := le_rfl
  ha' := le_rfl
  hk' := le_rfl
  hγ' := by norm_num
  hp' := by norm_num
  hq' := by norm_num
  good := by norm_num [direct,test]
  ceiling := by norm_num [test]

theorem enclose (K : Matrix Bool Bool ℝ) (nn : NN K) {a b : ℝ} (ha : K false false < a)
    (hb : a ≤ b) (h : 0 < K false true)
    (hl : (a-K false false)*(a-K true true) ≤ K false true*K true false)
    (hu : K false true*K true false ≤ (b-K false false)*(b-K true true)) :
    a ≤ rho K ∧ rho K ≤ b := by
  let w (x : ℝ) (i : Bool) := if i then x-K false false else K false true
  constructor
  · apply Supply.sub (w:=w a) nn ⟨false,h⟩
    intro i
    cases i <;> simp [mulVec,dotProduct,w] <;> linarith
  apply Supply.sup (v:=w b) nn _ ((nn false false).trans (ha.le.trans hb))
  · intro i
    cases i <;> simp [mulVec,dotProduct,w] <;> linarith
  intro i
  cases i <;> simp [w,h,ha.trans_le hb]

theorem coefficients :
    measured.rate ∈ Icc (0.6060352:ℝ) 0.6060353 ∧
    rho (measured.tilt (1/2)) ∈ Icc (0.5586437:ℝ) 0.5586438 := by
  rw [←identity,mem_Icc,mem_Icc]
  constructor
  · apply enclose _ (measured.nn zero_le_one) <;>
      norm_num [tilt,measured,Rates.base,Rates.flip,Supply.one,v,test,direct]
  apply enclose _ (measured.nn (by norm_num)) <;>
    norm_num [tilt,measured,Rates.base,Rates.flip,Supply.one,v,test,direct]

theorem sixteenth :
    2*(0.5587:ℝ)^16 < (0.6060:ℝ)^16 ∧ measured.certificate 16 := by
  refine ⟨by norm_num,?_⟩
  apply certified _ (z:=1/2) (d:=1.045) (by norm_num) (by norm_num)
  · linarith [coefficients.1.1,coefficients.2.2]
  intro n
  have ht := one_le_pow₀ (show (1:ℝ) ≤ 1.045^16*(1/2) by norm_num) (n:=n/16)
  rw [mul_pow,←pow_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le _ _)) (by positivity))

theorem ratios :
    measured.rate/measured.base ∈ Ioo (1.26257:ℝ) 1.26258 ∧
    measured.base/measured.rate ∈ Ioo (0.79203:ℝ) 0.79204 := by
  have hb : measured.base = 0.48 := by norm_num [measured,Rates.base,direct]
  have h := measured.base_pos.trans measured.gap.1
  rw [hb,mem_Ioo,mem_Ioo,lt_div_iff₀ (by norm_num),div_lt_iff₀ (by norm_num),
    lt_div_iff₀ h,div_lt_iff₀ h]
  constructor <;> constructor <;> linarith [coefficients.1.1,coefficients.1.2]

theorem scale : (log (measured.rate/measured.base))⁻¹ ∈ Ioo (4.288:ℝ) 4.290 := by
  have hp := ratios.1
  have h : 0 < log (measured.rate/measured.base) := by
    exact log_pos (by linarith [hp.1])
  have he := abs_le.mp (exp_bound (x:=1/4.288) (by norm_num) (n:=7) (by norm_num))
  have hs := abs_le.mp (exp_bound (x:=1/4.290) (by norm_num) (n:=7) (by norm_num))
  norm_num [Finset.sum_range_succ,Nat.factorial] at he hs
  rw [mem_Ioo,lt_inv_comm₀ (by norm_num) h,inv_lt_comm₀ h (by norm_num),
    log_lt_iff_lt_exp (by linarith [hp.1]),lt_log_iff_exp_lt (by linarith [hp.1]),←one_div,←one_div]
  constructor <;> linarith [hp.1,hp.2]

end RenewableSelfRevision.Ensemble.Drive
