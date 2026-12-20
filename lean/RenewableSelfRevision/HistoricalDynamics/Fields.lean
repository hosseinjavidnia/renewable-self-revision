import RenewableSelfRevision.HistoricalDynamics.Phase
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Fields
open Predictor Filter Topology MeasureTheory Real
open scoped Classical Matrix Matrix.Norms.Operator

variable {S : Type*} [Fintype S] (G : Matrix S S ℝ) (ω : ℝ) (a : ℝ → ℝ)

def killed (t : ℝ) := exp (-ω * t) • flow G (a t)

theorem start (ha : a 0 = 0) : killed G ω a 0 = 1 := by
  simp [killed,ha,flow_zero]

theorem derivative {t g : ℝ} (ha : HasDerivAt a g t) :
    HasDerivAt (killed G ω a) (killed G ω a t * (g • G - ω • (1:Matrix S S ℝ))) t := by
  have hh := ((((hasDerivAt_id' t).const_mul (-ω)).exp).smul
    ((forward G (a t)).scomp t ha))
  simp only [Function.comp_def, mul_one] at hh
  simp only [killed,mul_sub,mul_smul_comm,smul_mul_assoc,mul_one]
  convert hh using 1
  module

def ligand (K x : ℝ) := (1+K*exp (-x))⁻¹

variable {K : ℝ} (hp : 0 < K)
include hp

theorem range (x : ℝ) : ligand K x ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨inv_pos.mpr (by positivity), inv_lt_one_of_one_lt₀ (by linarith [mul_pos hp (exp_pos (-x))])⟩

theorem ligandDerivative (x : ℝ) :
    HasDerivAt (ligand K) (ligand K x * (1-ligand K x)) x := by
  have hn : 0 < 1+K*exp (-x) := by positivity
  convert ((((hasDerivAt_id' x).neg.exp.const_mul K).const_add 1).inv hn.ne') using 1
  simp only [ligand,Pi.neg_apply]
  field_simp
  ring

theorem strict : StrictMono (ligand K) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(ligandDerivative hp x).deriv]
  exact mul_pos (range hp x).1 (sub_pos.mpr (range hp x).2)

theorem bounded (x y : ℝ) : |ligand K x - ligand K y| ≤ (1/4:ℝ)*|x-y| := by
  simp only [← Real.norm_eq_abs]
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
    (fun z _ => (ligandDerivative hp z).hasDerivWithinAt) _ convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  intro z _
  rw [Real.norm_eq_abs,abs_of_pos (mul_pos (range hp z).1 (sub_pos.mpr (range hp z).2))]
  nlinarith [sq_nonneg (ligand K z - 1/2)]

omit hp

theorem corridor {T J b : ℝ} (hT : 0 < T) (hJ : 1 ≤ J) (hb : b = √(2*T*log (8*J))) :
    2*J*exp (-(b^2)/(2*T)) = 1/4 := by
  have hj : 0 < 8 * J := by linarith
  rw [hb,Real.sq_sqrt (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))),
      neg_div, mul_div_cancel_left₀ _ (by positivity : 2*T ≠ 0),exp_neg,exp_log hj]
  field_simp
  ring

end RenewableSelfRevision.HistoricalDynamics.Fields
