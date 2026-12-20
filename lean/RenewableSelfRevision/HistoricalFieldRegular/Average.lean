import RenewableSelfRevision.HistoricalFieldRegular.Slope
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldRegular
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open HistoricalFieldForward HistoricalFieldAudit
open scoped NNReal
variable {ι : Type*} [Fintype ι]

variable {X P : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P] (μ : Measure P)
    [IsFiniteMeasure μ] {f g : Form (P × X) ι}

def avg (μ : Measure P) (f : Form (P × X) ι) (z : X × (ι → ℝ)) :=
  ∫ p, f ((p,z.1),z.2) ∂μ

structure Bdd (f : Form X ι) : Prop where
  cont : Continuous f
  unif : ∃ K : ℝ, ∀ z, |f z| ≤ K

theorem Fast.bdd {X : Type*} [TopologicalSpace X] {f : Form X ι} (h : Fast f) : Bdd f :=
  ⟨h.cont,h.unif⟩

omit [Fintype ι] [FirstCountableTopology X] in
theorem Bdd.int (h : Bdd f) x y : Integrable (fun p => f ((p,x),y)) μ := by
  obtain ⟨K,hK⟩ := h.unif
  exact (integrable_const K).mono'
    (h.cont.comp ((continuous_id.prodMk continuous_const).prodMk continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun p => hK _)

theorem Bdd.avg (h : Bdd f) : Bdd (avg μ f) := by
  obtain ⟨K,hK⟩ := h.unif
  refine ⟨continuous_of_dominated (bound:=fun _ => K)
    (fun z => (h.int μ z.1 z.2).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => hK _) (integrable_const _)
    (Eventually.of_forall fun p => ?_),∫ _ : P, K ∂μ,fun z => ?_⟩
  · exact h.cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  exact abs_integral_le_integral_abs.trans
    (integral_mono (h.int μ _ _).abs (integrable_const _) (fun _ => hK _))

theorem Fast.avg (h : Fast f) : Fast (avg μ f) := by
  obtain ⟨k,hk,C,hC,hb⟩ := h.dec
  refine ⟨(h.bdd.avg μ).cont,k,hk,μ.real univ*C,by positivity,fun z => ?_⟩
  refine abs_integral_le_integral_abs.trans ((integral_mono (h.bdd.int μ z.1 z.2).abs
    (integrable_const (C*exp (-k*size z.2))) (fun p => hb _)).trans ?_)
  rw [integral_const,smul_eq_mul,mul_assoc]

variable [DecidableEq ι]
omit [Fintype ι] [FirstCountableTopology X] in
theorem D.avg {i : ι} (h : D i f g) (hf : Bdd f) (hg : Bdd g) :
    D i (avg μ f) (avg μ g) := by
  intro x y s
  obtain ⟨K,hK⟩ := hg.unif
  let F (f : Form (P × X) ι) (u : ℝ) (p : P) := f ((p,x),PDE.shift i u y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (x₀:=s) (F:=F f) (F':=F g) (bound:=fun _ => K) (by norm_num : (0:ℝ) < 1)
    (Eventually.of_forall fun _ => (hf.int μ _ _).aestronglyMeasurable)
    (hf.int μ _ _) (hg.int μ _ _).aestronglyMeasurable
    (Eventually.of_forall fun _ _ _ => hK _) (integrable_const _)
    (Eventually.of_forall fun p u _ => h (p,x) y u)).2

end RenewableSelfRevision.HistoricalFieldRegular
