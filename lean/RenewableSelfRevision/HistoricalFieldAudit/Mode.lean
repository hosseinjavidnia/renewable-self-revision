import RenewableSelfRevision.HistoricalFieldAudit.Bridge

/-! A scalar Ornstein–Uhlenbeck convolution in law by deterministic time change. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldAudit
open ProbabilityTheory MeasureTheory
open scoped NNReal

structure Mode where
  a : ℝ
  σ : ℝ
  ha : 0 < a
  hs : 0 < σ

namespace Mode
variable (m : Mode)

def c (t : ℝ≥0) : ℝ := Real.exp (-m.a * t)
def U (t : ℝ≥0) : ℝ≥0 :=
  ⟨m.σ^2 * (Real.exp (2*m.a*t) - 1) / (2*m.a), by
    have := m.ha
    have : 0 ≤ Real.exp (2*m.a*t) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
    positivity⟩
def c2 (t : ℝ≥0) : ℝ≥0 := ⟨m.c t ^ 2,sq_nonneg _⟩
def var (t : ℝ≥0) : ℝ≥0 := m.c2 t * m.U t

theorem cpos (t : ℝ≥0) : 0 < m.c t := Real.exp_pos _
@[simp] theorem cmul (s t : ℝ≥0) : m.c (s+t) = m.c s * m.c t := by
  simp [c,mul_add,Real.exp_add]

theorem Upos {t : ℝ≥0} (ht : 0 < t) : 0 < m.U t := by
  have := m.ha
  have := m.hs
  have : 0 < Real.exp (2*m.a*t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  change 0 < m.σ^2 * (Real.exp (2*m.a*t) - 1) / (2*m.a)
  positivity

theorem Umono : Monotone m.U := by
  intro s t h
  have := m.ha
  change m.σ^2 * (Real.exp (2*m.a*s) - 1) / (2*m.a) ≤
    m.σ^2 * (Real.exp (2*m.a*t) - 1) / (2*m.a)
  gcongr

@[fun_prop] theorem Ucontinuous : Continuous m.U := by unfold U; fun_prop
@[fun_prop] theorem ccontinuous : Continuous m.c := by unfold c; fun_prop

theorem varPos {t : ℝ≥0} (ht : 0 < t) : 0 < m.var t :=
  mul_pos (show (0:ℝ) < m.c t ^ 2 from sq_pos_of_pos (m.cpos t)) (m.Upos ht)

theorem c_sq (t : ℝ≥0) : m.c t ^ 2 = Real.exp (-(2*m.a*t)) := by
  unfold c
  rw [sq,← Real.exp_add]
  congr 1; ring

theorem var_eq (t : ℝ≥0) :
    (m.var t : ℝ) = m.σ^2 * (1 - Real.exp (-(2*m.a*t))) / (2*m.a) := by
  simp only [var,c2,U,NNReal.coe_mul,NNReal.coe_mk,c_sq]
  have e : Real.exp (-(2*m.a*t)) * Real.exp (2*m.a*t) = 1 := by
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [← mul_div_assoc]
  congr 1
  linear_combination m.σ ^ 2 * e

theorem varMono : Monotone m.var := by
  intro s t h
  rw [← NNReal.coe_le_coe,m.var_eq,m.var_eq]
  have := m.ha
  gcongr

theorem var_innovation (s h : ℝ≥0) :
    (m.var (s+h) : ℝ) = m.c h ^ 2 * m.var s + m.var h := by
  simp only [var_eq,c_sq,NNReal.coe_add,mul_add,neg_add,Real.exp_add]
  ring

def Z (t : ℝ≥0) (ω : Ω) : ℝ := m.c t * brownian (m.U t) ω

theorem Zlaw (t : ℝ≥0) : MeasurePreserving (m.Z t) gaussianLimit (gaussianReal 0 (m.var t)) := by
  have e : m.Z t = (fun x => m.c t * x) ∘ brownian (m.U t) := rfl
  rw [e]
  refine ⟨measurable_const.mul (measurable_brownian _),?_⟩
  rw [← Measure.map_map (by fun_prop) (measurable_brownian _),hasLaw_brownian_eval.map_eq,
    gaussianReal_map_const_mul,mul_zero]
  rfl

theorem innovation (s h : ℝ≥0) :
    MeasurePreserving (fun ω => m.Z (s+h) ω - m.c h * m.Z s ω)
      gaussianLimit (gaussianReal 0 (m.var h)) := by
  have eu := m.Umono (show s ≤ s + h from le_self_add)
  have eA : m.c2 (s+h) * (m.U (s+h) - m.U s) = m.var h := by
    apply NNReal.eq
    rw [NNReal.coe_mul,NNReal.coe_sub eu,mul_sub]
    change (m.var (s+h) : ℝ) - m.c (s+h)^2 * ↑(m.U s) = _
    rw [m.var_innovation,m.cmul]
    simp only [var,c2,NNReal.coe_mul,NNReal.coe_mk]
    ring
  have e : (fun ω => m.Z (s+h) ω - m.c h * m.Z s ω) =
      (fun x => m.c (s+h) * x) ∘ (brownian (m.U (s+h)) - brownian (m.U s)) := by
    ext ω
    simp [Z]; ring
  rw [e]
  have hm : Measurable (brownian (m.U (s+h)) - brownian (m.U s)) := (measurable_brownian (m.U (s+h))).sub (measurable_brownian (m.U s))
  refine ⟨measurable_const.mul hm,?_⟩
  rw [← Measure.map_map (by fun_prop) hm,(Wiener.scalar_law eu).map_eq,
    gaussianReal_map_const_mul,mul_zero]
  exact congrArg (gaussianReal 0) eA

def coeff (T s : ℝ≥0) := m.c (T-s) * (m.var s : ℝ) / m.var T

theorem coeff_bounds (T : ℝ≥0) {s : ℝ≥0} (h : s ≤ T) :
    0 ≤ m.coeff T s ∧ m.coeff T s ≤ 1 := by
  have h₁ := m.cpos (T-s)
  have h₂ : m.c (T-s) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr m.ha.le) (NNReal.coe_nonneg _))
  have h₃ : (m.var s : ℝ) ≤ m.var T := by exact_mod_cast m.varMono h
  unfold coeff
  refine ⟨by positivity,div_le_of_le_mul₀ (by positivity) (by norm_num) ?_⟩
  rw [one_mul]
  exact (mul_le_of_le_one_left (by positivity) h₂).trans h₃

theorem reconstruct (T : ℝ≥0) {s : ℝ≥0} (h : s ≤ T) (ω : Ω) :
    m.c s * residual (m.U T) ω (m.U s) + m.coeff T s * m.Z T ω = m.Z s ω := by
  have e : m.c T = m.c s * m.c (T-s) := by
    rw [← m.cmul,add_tsub_cancel_of_le h]
  change m.c s * res (min (m.U s) (m.U T)) (m.U T) ω + _ = _
  rw [min_eq_left (m.Umono h)]
  simp only [res,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,coeff,Z,var,c2,NNReal.coe_mul,NNReal.coe_mk]
  by_cases hu : (m.U T : ℝ) = 0
  · simp [hu]
  rw [e]
  have hs := m.cpos s
  have ht := m.cpos (T-s)
  field_simp
  ring

end Mode
end RenewableSelfRevision.HistoricalFieldAudit
