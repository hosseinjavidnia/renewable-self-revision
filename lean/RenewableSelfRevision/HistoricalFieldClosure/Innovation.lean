import RenewableSelfRevision.HistoricalFieldClosure.Energy

/-! Unconditional Gaussian energy of the free trajectory and integrability of its envelope. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open scoped NNReal
open HistoricalFieldAudit
namespace Noise
variable (m : Mode)

def innovation (t : ℝ≥0) (w : Path) := m.c t * (w (m.U t)-w (m.U 0))

theorem innovation_law (t : ℝ≥0) :
    HasLaw (innovation m t) (gaussianReal 0 (m.var t)) BM := by
  have hm : Measurable (innovation m t) :=
    measurable_const.mul ((Wiener.eval_measurable _).sub (Wiener.eval_measurable _))
  have he : innovation m t ∘ raw = (fun w => m.Z (0+t) w - m.c t * m.Z 0 w) := by
    funext w
    rw [zero_add]
    change m.c t * (brownian (m.U t) w-brownian (m.U 0) w) =
      m.c t * brownian (m.U t) w - m.c t * (m.c 0 * brownian (m.U 0) w)
    simp [Mode.c,mul_sub]
  refine ⟨hm.aemeasurable,?_⟩
  rw [BM,← raw_law.map_eq,Measure.map_map hm raw_measurable,he,(m.innovation 0 t).map_eq]

variable {ι : Type*} [Fintype ι] (M : ι → Mode)

theorem free_energy (t : ℝ≥0) (y : ι → ℝ) {a : ℝ} (ha : ∀ i, a ≤ (M i).a) :
    Integrable (fun w => ∑ i, free M w y t i ^ 2) (law ι) ∧
    (∫ w, ∑ i, free M w y t i ^ 2 ∂law ι) ≤
      exp (-2*a*t)*(∑ i, y i ^ 2) + t * ∑ i, (M i).σ^2 := by
  let Z (w : ι → Path) (i : ι) := innovation (M i) t (w i)
  have he (w : ι → Path) (i : ι) : free M w y t i = (M i).c t * y i + Z w i := by
    simp [free,move_formula,Z,innovation,attenuation,Mode.c]
  have hz (i) : HasLaw (fun w => Z w i) (gaussianReal 0 ((M i).var t)) (law ι) :=
    (innovation_law (M i) t).comp
      (measurePreserving_eval (fun _ : ι => BM) i).hasLaw
  have hi := energy_step (X:=fun _ => y) (Z:=Z) M t ha
    (fun _ => memLp_const _) hz (fun _ => indepFun_const_left _ _)
  simpa only [he,integral_const,measureReal_univ_eq_one,one_smul] using hi

theorem envelope_energy {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (hm : ∀ i, a ≤ (M i).a)
    (B : ℝ) (y : ι → ℝ) :
    (∫⁻ w, ENNReal.ofReal (envelope a B t (free M w y t)) ∂law ι) ≤
      ENNReal.ofReal ((1+a*t) * (exp (-2*a*t)*(∑ i, y i ^ 2) + t * ∑ i, (M i).σ^2)
      + (1+1/(a*t)) * (t^2*B^2)) := by
  obtain ⟨hi,hb⟩ := free_energy M ⟨t,ht.le⟩ y hm
  simp only [NNReal.coe_mk] at hi hb
  let F (w) := envelope a B t (free M w y t)
  have hf : Integrable F (law ι) :=
    (hi.const_mul (1+a*t)).add (integrable_const _)
  have hp (w) : 0 ≤ F w := by unfold F envelope; positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hp)]
  apply ENNReal.ofReal_le_ofReal
  unfold F envelope
  rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1+a*t)) _

end Noise
end RenewableSelfRevision.HistoricalFieldClosure
