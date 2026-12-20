import RenewableSelfRevision.HistoricalFieldClosure.Conservation

/-! Conditional energy estimate from eventwise invariants of the assembled law. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal

def V {I X ι : Type*} [Fintype ι] (z : State I X ι) := ∑ i, z.2.2 i ^ 2
theorem Vpos {I X ι : Type*} [Fintype ι] (z : State I X ι) : 0 ≤ V z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _
@[fun_prop] theorem Vmeas {I X ι : Type*} [MeasurableSpace I] [MeasurableSpace X] [Fintype ι] :
    Measurable (V : State I X ι → ℝ) := by unfold V; fun_prop

def envelope {ι : Type*} [Fintype ι] (a B t : ℝ) (u : ι → ℝ) :=
  (1+a*t) * (∑ i, u i ^ 2) + (1+1/(a*t)) * (t^2*B^2)

theorem envelope_bound {ι : Type*} [Fintype ι] {a B t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (y u : ι → ℝ) (hy : ∑ i, (y i-u i)^2 ≤ (t*B)^2) :
    ∑ i, y i ^ 2 ≤ envelope a B t u := by
  rw [mul_pow] at hy
  have he := HistoricalFieldAudit.displaced u (fun i => y i-u i) (mul_pos ha ht)
  simp_rw [add_sub_cancel] at he
  exact he.trans (add_le_add_left (mul_le_mul_of_nonneg_left hy (by positivity)) _)

namespace Channels
open HistoricalFieldAudit
open scoped NNReal
variable {I X ι : Type*} [TopologicalSpace I] [MeasurableSpace I] [BorelSpace I]
    [DiscreteTopology I] [Fintype I] [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [Fintype ι]

variable (C : Channels I) (G : Gate (X × (ι → ℝ))) (b : Background X)
    (m : ι → Mode) (c : I → ι → ℝ)

theorem conditional_energy (x : State I X ι) (w : ι → Path) {a B t : ℝ}
    (ha : 0 < a) (hb : 0 ≤ B) (hc : ∀ phase, ∑ i, c phase i ^ 2 ≤ B^2) (ht : 0 < t) :
    (∫⁻ y, ENNReal.ofReal (V y) ∂(C.law G b m c).conditional t (w,x)) ≤
      ENNReal.ofReal (envelope a B t (Noise.free m w x.2.2 t)) := by
  let Q (z : Lift (ι → Path) (State I X ι)) := z.1.2 = w ∧ 0 ≤ z.1.1 ∧
    ∑ i, (z.2.2.2 i - Noise.free m w x.2.2 z.1.1 i)^2 ≤ (z.1.1*B)^2
  let L := (C.law G b m c).run
  have hs : Q ((0,w),x) := by simp [Q,Noise.free,Noise.move_start]
  have hf (z u) (h : Q z) (hu : L.now z ≤ u) : Q (L.advance z u) := by
    refine ⟨h.1,h.2.1.trans hu,?_⟩
    change ∑ i, (Noise.move (m i) (c z.2.1 i) (z.1.2 i) z.1.1 u (z.2.2.2 i) -
      Noise.free m w x.2.2 u i)^2 ≤ (u*B)^2
    rw [h.1]
    exact Noise.propagate m w _ _ _ h.2.1 hu hb (hc _) h.2.2
  have hj (z) (h : Q z) : ∀ᵐ y ∂L.mark z, Q y := by
    filter_upwards [C.conserve G b m c z] with y hy
    simpa only [Q,hy.1,hy.2] using h
  have hm : Measurable (fun z : Lift (ι → Path) (State I X ι) => ENNReal.ofReal (V z.2)) :=
    (Vmeas.comp measurable_snd).ennreal_ofReal
  let D := ENNReal.ofReal (envelope a B t (Noise.free m w x.2.2 t))
  rw [(C.law G b m c).conditional_test _ _ _ Vmeas.ennreal_ofReal]
  have h := L.invariant Q hf hj ((0,w),x) t hs ht.le hm (measurable_const (a:=D))
    (fun z hz e => ENNReal.ofReal_le_ofReal (envelope_bound ha ht _ _
      (by rw [← show z.1.1 = t from e]; exact hz.2.2)))
  simpa only [lintegral_const,measure_univ,mul_one] using h

end Channels
end RenewableSelfRevision.HistoricalFieldClosure
