import RenewableSelfRevision.HistoricalFieldForward.Spatial
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace PDE
open Wave
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open HistoricalFieldAudit (Mode)
abbrev Data (ι : Type*) := (ι → ℝ) → ℝ
def flux (m : ι → Mode) (c : ι → ℝ) (q : Data ι) (j : ι) (y : ι → ℝ) :=
  ((m j).a * y j + c j) * q y
def divergence (m : ι → Mode) (D DD : ι → Data ι) (j : ι) (y : ι → ℝ) :=
  D j y + (m j).σ^2/2 * DD j y
def op (m : ι → Mode) (D DD : ι → Data ι) (h : Data ι) (y : ι → ℝ) :=
  h y + ∑ j, divergence m D DD j y
def term (m : ι → Mode) (c ξ : ι → ℝ) (j : ι) (y : ι → ℝ) :=
  W ξ y * Wave.gen (m j) (c j) (y j) (ξ j)
structure Jet (m : ι → Mode) (c : ι → ℝ) (q h : Data ι)
    (D U DD : ι → Data ι) : Prop where
  rate : Integrable h
  drift : ∀ j, Partial j (flux m c q j) (D j)
  gradient : ∀ j, Partial j q (U j)
  laplace : ∀ j, Partial j (U j) (DD j)

theorem Partial.last {i : ι} {f g : Data ι} (h : Partial i f g) : Integrable g := by
  obtain ⟨H,hH,hb⟩ := h.envelope
  exact hH.mono' h.cont'.aestronglyMeasurable (Eventually.of_forall fun y => by
    simpa [shift] using hb y 0 (Metric.mem_ball_self one_pos))

variable {m : ι → Mode} {c : ι → ℝ} {q h : Data ι} {D U DD : ι → Data ι}
    (J : Jet m c q h D U DD)
include J

theorem Jet.div (j) : Integrable (divergence m D DD j) :=
  (J.drift j).last.add ((J.laplace j).last.const_mul _)

omit J [DecidableEq ι] in
theorem term_eq (ξ : ι → ℝ) (j : ι) (y : ι → ℝ) :
    q y • term m c ξ j y =
      (flux m c q j y • W ξ y) * (-(ξ j:ℂ)*Complex.I) +
      (q y • W ξ y) * (-(ξ j:ℂ)^2) * (((m j).σ:ℂ)^2/2) := by
  simp only [term,Wave.gen,flux,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add,
    Complex.ofReal_sub,Complex.ofReal_neg]
  ring

theorem Jet.term_int (ξ : ι → ℝ) (j : ι) : Integrable (fun y => q y • term m c ξ j y) := by
  simp_rw [term_eq]
  exact ((finite (J.drift j).integrable ξ).mul_const _).add
    (((finite (J.gradient j).integrable ξ).mul_const _).mul_const _)

theorem Jet.coordinate (ξ : ι → ℝ) (j : ι) :
    FT (divergence m D DD j) ξ = ∫ y, q y • term m c ξ j y := by
  have he : FT (divergence m D DD j) ξ =
      FT (D j) ξ + ((m j).σ^2/2:ℝ) • FT (DD j) ξ := by
    unfold FT divergence
    simp_rw [add_smul,mul_smul]
    rw [integral_add (finite (J.drift j).last ξ)
      ((finite (J.laplace j).last ξ).fun_smul _),integral_smul]
  simp_rw [term_eq]
  rw [he,derivative (J.drift j),second (J.gradient j) (J.laplace j),
    integral_add ((finite (J.drift j).integrable ξ).mul_const _)
      (((finite (J.gradient j).integrable ξ).mul_const _).mul_const _)]
  simp only [FT,integral_mul_const,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  ring

end PDE

end RenewableSelfRevision.HistoricalFieldForward
