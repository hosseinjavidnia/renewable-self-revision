import RenewableSelfRevision.HistoricalFieldAudit.Corridor

noncomputable section
namespace RenewableSelfRevision.HistoricalSignalAudit
open HistoricalFieldAudit ProbabilityTheory MeasureTheory Filter Topology Real Set
open scoped NNReal Classical

def excursion (T : ℝ≥0) (b : ℝ) : Set Ω := {ω | ∃ s ≤ T,b < |brownian s ω|}

theorem measurable_excursion (T : ℝ≥0) (b : ℝ) : MeasurableSet (excursion T b) := by
  let U := ⋃ s ∈ Set.Iic T,{w : Path | b < |w s|}
  have hu : IsOpen U := isOpen_iUnion fun s => isOpen_iUnion fun _ =>
    isOpen_lt continuous_const (by fun_prop)
  have he : excursion T b = raw ⁻¹' U := by ext ω;simp [U,raw,excursion]
  rw [he]
  exact raw_measurable hu.measurableSet

def damp (a : ℝ) (ha : 0 < a) : Mode := ⟨a,1,ha,one_pos⟩

theorem cover (T : ℝ≥0) {a : ℝ} (ha : 0 < a) {s : ℝ≥0} (hs : s ≤ T) :
    ∃ t ≤ T,(damp a ha).U t = s := by
  have he : T ≤ (damp a ha).U T := by
    rw [← NNReal.coe_le_coe]
    simp only [Mode.U,damp,NNReal.coe_mk,one_pow,one_mul]
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.add_one_le_exp (2*a*T)]
  have hz : (damp a ha).U 0 = 0 := by ext;simp [Mode.U]
  obtain ⟨t,ht,hu⟩ := intermediate_value_Icc (show (0:ℝ≥0) ≤ T from zero_le _)
    (damp a ha).Ucontinuous.continuousOn
    (show s ∈ Icc ((damp a ha).U 0) ((damp a ha).U T) from ⟨by rw [hz];exact zero_le _,hs.trans he⟩)
  exact ⟨t,ht.2,hu⟩

theorem strict {T : ℝ≥0} (ht : 0 < T) {b : ℝ} (hb : 0 ≤ b) :
    gaussianLimit.real (excursion T b) ≤ 2*exp (-(b^2/(2*T))) := by
  let f (a : ℝ) := 2*exp (-((exp (-a*T)*b)^2/(2*T)))
  have he : Tendsto f (𝓝[>] 0) (𝓝 (2*exp (-(b^2/(2*T))))) := by
    have hc : Continuous f := by unfold f;fun_prop
    simpa [f] using (hc.continuousWithinAt (x:=0) (s:=Set.Ioi 0)).tendsto
  apply ge_of_tendsto he
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hu : 0 < a := ha
  let m := damp a hu
  have hm := m.maximal (show 0 ≤ exp (-a*T)*b by positivity) ht
  apply le_trans _ hm
  refine measureReal_mono ?_
  rintro ω ⟨s,hs,hh⟩
  obtain ⟨t,ht',he'⟩ := cover T hu hs
  refine ⟨t,ht',?_⟩
  change 1 * (exp (-a*T)*b) < |exp (-a*t)*brownian ((damp a hu).U t) ω|
  rw [one_mul,he',abs_mul,abs_of_pos (exp_pos _)]
  have hx : exp (-a*T) ≤ exp (-a*t) := exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left ht' (neg_nonpos.mpr hu.le))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx hb)
    (mul_lt_mul_of_pos_left hh (exp_pos _))

theorem closed {T : ℝ≥0} (ht : 0 < T) {b : ℝ} (hb : 0 < b) :
    gaussianLimit.real {ω | ∃ s ≤ T,b ≤ |brownian s ω|} ≤ 2*exp (-(b^2/(2*T))) := by
  let f (z : ℝ) := 2*exp (-(z^2/(2*T)))
  have hc : Continuous f := by unfold f;fun_prop
  apply ge_of_tendsto (hc.continuousWithinAt (x:=b) (s:=Set.Iio b)).tendsto
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)] with z hz h
  apply le_trans _ (strict ht (show 0 ≤ z from le_of_lt h))
  exact measureReal_mono fun ω ⟨s,hs,hh⟩ => ⟨s,hs,lt_of_lt_of_le hz hh⟩

end RenewableSelfRevision.HistoricalSignalAudit
