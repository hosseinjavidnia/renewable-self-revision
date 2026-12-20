import RenewableSelfRevision.HistoricalSignalAudit.Wrap
import RenewableSelfRevision.Remote.Entry

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit.Circle
open HistoricalFieldAudit ProbabilityTheory MeasureTheory Filter Topology Real Set
open scoped NNReal Classical

variable {p D b μ : ℝ} {T : ℝ≥0}

def variance (D T : ℝ≥0) : ℝ≥0 := 2*D*T

def angle (hp : 0 < p) (D x : ℝ) (T : ℝ≥0) (ω : Ω) :=
  toIcoMod hp 0 (x+√(2*D)*brownian T ω)

theorem orientation (hp : 0 < p) (D : ℝ≥0) (x : ℝ) (T : ℝ≥0) :
    MeasurePreserving (angle hp D x T) gaussianLimit
      ((gaussianReal x (variance D T)).map (toIcoMod hp 0)) := by
  let f (z : ℝ) := √(2*D)*z
  let g (z : ℝ) := x+z
  have hh : angle hp D x T = toIcoMod hp 0 ∘ g ∘ f ∘ brownian T := rfl
  rw [hh]
  refine ⟨(wrapped hp).comp ((show Measurable g by unfold g;fun_prop).comp
    ((show Measurable f by unfold f;fun_prop).comp (measurable_brownian _))),?_⟩
  unfold g f
  rw [←Measure.map_map (wrapped hp) (by fun_prop),←Measure.map_map (by fun_prop) (by fun_prop),
    ←Measure.map_map (by fun_prop) (measurable_brownian _),hasLaw_brownian_eval.map_eq,
    gaussianReal_map_const_mul,mul_zero,gaussianReal_map_const_add,zero_add]
  have he : (⟨(√(2*(D:ℝ)))^2,sq_nonneg _⟩ : ℝ≥0) = (2*D : ℝ≥0) := by
    ext
    change (√(2*(D:ℝ)))^2 = ((2*D : ℝ≥0):ℝ)
    rw [sq_sqrt (by positivity)]
    norm_cast
  rw [he,variance]

def safe (b : ℝ) (T : ℝ≥0) : Set Ω := {ω | ∀ t ≤ T,|brownian t ω| < b}

theorem measurable_safe (b : ℝ) (T : ℝ≥0) : MeasurableSet (safe b T) := by
  let U := {x : ℝ | |x| < b}
  have hu : IsOpen U := isOpen_lt continuous_id.abs continuous_const
  have hk : IsCompact (Iic T) := by
    rw [← Icc_bot];exact isCompact_Icc
  have hv := ContinuousMap.isOpen_setOf_mapsTo hk hu
  exact raw_measurable hv.measurableSet

theorem stay (ht : 0 < T) (hb : 0 < b) :
    1-2*exp (-(b^2/(2*T))) ≤ gaussianLimit.real (safe b T) := by
  have hh : (safe b T)ᶜ = {ω | ∃ t ≤ T,b ≤ |brownian t ω|} := by
    ext ω
    simp [safe]
  have he := closed ht hb
  rw [←hh,measureReal_compl (measurable_safe b T),measureReal_univ_eq_one] at he
  linarith

theorem inArc (hp : 0 < p) (hd : 0 < D) {x : ℝ} {J : Set ℝ}
    (hj : ∀ z : ℝ,|z| < b → toIcoMod hp 0 (x+z) ∈ J)
    {ω : Ω} (h : ω ∈ safe (b/√(2*D)) T) {t : ℝ≥0} (ht : t ≤ T) :
    angle hp D x t ω ∈ J := by
  apply hj
  rw [abs_mul,abs_of_pos (show 0 < √(2*D) by positivity),mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp (h t ht)

def radius (D b : ℝ) := b^2/(4*D*log 4)

theorem positive (hd : 0 < D) (hb : 0 < b) :
    0 < radius D b := by
  have := log_pos (show (1:ℝ)<4 by norm_num)
  unfold radius
  positivity

theorem small (hd : 0 < D) (ht : 0 < T) (h : (T:ℝ) < radius D b) :
    0 < 1-4*exp (-(b^2/(4*D*T))) := by
  have he := log_pos (show (1:ℝ)<4 by norm_num)
  have hc : log 4 < b^2/(4*D*T) := by
    unfold radius at h
    rw [lt_div_iff₀ (by positivity)] at h ⊢
    linarith
  rw [sub_pos,exp_neg,←div_eq_mul_inv,div_lt_one (exp_pos _)]
  exact (log_lt_iff_lt_exp (by norm_num)).mp hc

theorem guard (hd : 0 < D) (hb : 0 < b) (ht : 0 < T) (hm : 0 < μ) :
    exp (-(μ*T))*(1-4*exp (-(b^2/(4*D*T)))) ≤
    ((expMeasure μ).prod gaussianLimit).real (Ioi (T:ℝ) ×ˢ safe (b/√(2*D)) T) := by
  rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul,Remote.Entry.tail hm T.coe_nonneg,
    ENNReal.toReal_ofReal (exp_pos _).le]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have he : (b/√(2*D))^2/(2*T) = b^2/(4*D*T) := by
    rw [div_pow,sq_sqrt (by positivity)]
    ring
  have hf := stay ht (show 0 < b/√(2*D) by positivity)
  rw [he] at hf
  exact le_trans (by linarith [exp_pos (-(b^2/(4*D*T)))]) hf

end RenewableSelfRevision.HistoricalSignalAudit.Circle
