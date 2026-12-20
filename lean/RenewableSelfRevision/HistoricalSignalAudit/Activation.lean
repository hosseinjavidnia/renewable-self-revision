import RenewableSelfRevision.HistoricalSignalAudit.Minorization
import RenewableSelfRevision.HistoricalInformation.Onset

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit
open HistoricalFieldAudit MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Classical

namespace Circle
variable {J : Set ℝ} {D p : ℝ}

theorem inside (hp : 0 < p) (h : IsOpen J) (hs : J ⊆ Ioo 0 p) (hn : J.Nonempty) :
    ∃ B : Set ℝ,MeasurableSet B ∧ 0 < volume (B ∩ Ico 0 p) ∧
      ∃ b > (0:ℝ),∀ x ∈ B,∀ z : ℝ,|z| < b → toIcoMod hp 0 (x+z) ∈ J := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp h x hx
  let B := Icc (x-r/2) (x+r/2)
  have he (y : ℝ) (hy : y ∈ B) (z : ℝ) (hz : |z| < r/2) : y+z ∈ J := by
    apply hB
    rw [Metric.mem_ball,Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hy.1,(abs_lt.mp hz).1], by linarith [hy.2,(abs_lt.mp hz).2]⟩
  have hc : B ⊆ Ico 0 p := by
    intro y hy
    exact Ioo_subset_Ico_self (hs (by simpa using he y hy 0 (by simp [hr])))
  refine ⟨B,measurableSet_Icc,?_,r/2,by positivity,?_⟩
  · rw [inter_eq_self_of_subset_left hc,Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  intro y hy z hz
  have hu := he y hy z hz
  rw [(toIcoMod_eq_self hp).mpr (by rw [zero_add];exact Ioo_subset_Ico_self (hs hu))]
  exact hu

end Circle

namespace Activation
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} [IsProbabilityMeasure μ]
    {A : Set W} {H : W → ℝ} {q a : ℝ}

def occurs (H : W → ℝ) := {z : W × ℝ | z.2 ≤ H z.1}

theorem ringing (ha : 0 ≤ a) (hq : 0 ≤ q)
    (h : q ≤ μ.real A) (hh : ∀ w ∈ A,a ≤ H w) :
    q*(1-exp (-a)) ≤ (μ.prod (expMeasure 1)).real (occurs H) := by
  letI := isProbabilityMeasure_expMeasure (show (0:ℝ) < 1 by norm_num)
  have hs : A ×ˢ Iic a ⊆ occurs H :=
    fun z hz => le_trans hz.2 (hh _ hz.1)
  have he : (expMeasure 1).real (Iic a) = 1-exp (-a) := by
    rw [←compl_Ioi,measureReal_compl measurableSet_Ioi,measureReal_univ_eq_one,
      measureReal_def,Remote.Entry.tail (by norm_num) ha,one_mul,ENNReal.toReal_ofReal (exp_pos _).le]
  apply le_trans _ (measureReal_mono hs)
  rw [measureReal_def,←he,Measure.prod_prod,ENNReal.toReal_mul]
  exact mul_le_mul h le_rfl measureReal_nonneg (hq.trans h)

variable {S : Type*} [MeasurableSpace S] {ν η : Measure S}
    {B : Set S} {k d : ℝ}

theorem block [IsFiniteMeasure η] (hm : MeasurableSet B)
    (hb : k*ν.real B ≤ η.real B)
    (hk : 0 ≤ d) {f : S → ℝ} (hi : Integrable f η)
    (hf : ∀ x ∈ B,d ≤ f x) :
    k*ν.real B*d ≤ ∫ x in B,f x ∂η := by
  apply le_trans (mul_le_mul_of_nonneg_right hb hk)
  rw [←smul_eq_mul,←setIntegral_const]
  exact setIntegral_mono_on (integrable_const d).integrableOn hi.integrableOn hm hf

end Activation
end RenewableSelfRevision.HistoricalSignalAudit
