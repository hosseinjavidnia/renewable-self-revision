import RenewableSelfRevision.HistoricalTransitionAudit.Cycles

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Cycles
open EntranceAudit MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical ProbabilityTheory

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Process S Ω) (x : S) (K : Kernel S Ω)
    (U : ℕ → Set Ω) (h : ℝ) (A D : Set S)

def elapsed (w : Ω) := cost U h (shift P (P.hit A) w)

def endTime (w : Ω) : ℝ≥0∞ :=
  if P.hit A w < P.hit D w then P.hit A w + elapsed P U h A w else ⊤

variable {A D} {c : ℝ}
    (hm : ∀ i, MeasurableSet (U i)) (hc : 0 < c) (hu : c ≤ 1) (hh : 0 < h)

theorem tail (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hg : Tested U c μ) (hc : 0 < c) (hu : c ≤ 1) (hh : 0 < h) (n : ℕ) :
    μ.real {w | ENNReal.ofReal (n*h) < cost U h w} ≤ (1-c)^n := by
  simp_rw [beyond U h hh]
  exact (estimate U hc hu hg 0).1 n

variable [PolishSpace S] [BorelSpace S]
    (hk : ∀ s,K s=P.law s) (ha : Measurable (P.hit A)) (hf : Measurable (P.hit D))
    (hs : (P.view x).Down (P.hit A)) (hd : (P.view x).Down (P.hit D))
    (hg : ∀ᵐ w ∂(P.law x).restrict (live (P.hit A) (P.hit D)),
      Tested U c (K (P.Z w (P.hit A w).toReal)))

include hk hm hc hu hh ha hs hd hg in
theorem mean [IsMarkovKernel K] :
    (∫⁻ w in live (P.hit A) (P.hit D), elapsed P U h A w ∂P.law x) ≤
    ENNReal.ofReal (h/c)*P.law x (live (P.hit A) (P.hit D)) := by
  let L := live (P.hit A) (P.hit D)
  let f (z : ℝ≥0∞ × S) := ∫⁻ w,cost U h w ∂K z.2
  have he : Measurable f :=
    Measurable.lintegral_kernel_prod_right (κ:=K.comap Prod.snd measurable_snd)
      (f:=fun (_ : ℝ≥0∞ × S) w => cost U h w)
      ((measured U h hm).comp measurable_snd)
  have hi := integrate P x K hk ha hs hd
    (f:=fun z => cost U h z.2) ((measured U h hm).comp measurable_snd)
  apply le_trans hi.le
  change (∫⁻ z,f z ∂entrance P x (P.hit A) (P.hit D)) ≤ _
  rw [entrance,lintegral_map he (stopped ha P.state P.cad)]
  have he' : (∫⁻ _ : Ω,ENNReal.ofReal (h/c) ∂(P.law x).restrict L) =
      ENNReal.ofReal (h/c)*P.law x L := by rw [lintegral_const,Measure.restrict_apply_univ]
  apply le_trans _ he'.le
  exact lintegral_mono_ae (hg.mono (fun _ hw => bound U h hm hc hu hw hh))

include hk hm hc hu hh ha hf hs hd hg in
theorem deadline [IsMarkovKernel K] (T : ℝ≥0∞) (n : ℕ) :
    ENNReal.ofReal (1-(1-c)^n)* P.law x {w | P.hit A w ≤ T ∧ P.hit A w < P.hit D w} ≤
      P.law x {w | endTime P U h A D w ≤ T+ENNReal.ofReal (n*h)} := by
  let E := {w | cost U h w ≤ ENNReal.ofReal (n*h)}
  let V := {w | P.hit A w ≤ T}
  let L := live (P.hit A) (P.hit D)
  have he : MeasurableSet E := measurableSet_le (measured U h hm) measurable_const
  have hv : MeasurableSet V := measurableSet_le ha measurable_const
  have hv' : (P.law x).restrict L V = P.law x {w | P.hit A w ≤ T ∧ P.hit A w < P.hit D w} := by
    rw [Measure.restrict_apply hv];rfl
  have hw : witnessed P A D T E ⊆ {w | endTime P U h A D w ≤ T+ENNReal.ofReal (n*h)} := by
    rintro w ⟨⟨hw,he⟩,hl⟩
    rw [mem_setOf_eq,endTime,if_pos (show P.hit A w < P.hit D w from hl)]
    exact add_le_add hw he
  apply le_trans _ (measure_mono hw)
  rw [atActivation P x K T hk ha hf hs hd he,←hv',←lintegral_indicator_const hv]
  apply lintegral_mono_ae
  filter_upwards [hg] with w hw
  by_cases hvw : P.hit A w ≤ T
  · rw [indicator_of_mem (show w ∈ V from hvw),if_pos hvw]
    let μ := K (P.Z w (P.hit A w).toReal)
    have ht := tail U h μ hw hc hu hh n
    have hc' : μ.real Eᶜ ≤ (1-c)^n := by simpa [E,compl_setOf] using ht
    rw [measureReal_compl he,measureReal_univ_eq_one] at hc'
    exact (ENNReal.ofReal_le_ofReal (show 1-(1-c)^n ≤ μ.real E by linarith)).trans_eq
      (ENNReal.ofReal_toReal (measure_ne_top μ _))
  simp [V,hvw]

include hk hm hc hu hh ha hf hs hd hg in
theorem exactEvent [IsMarkovKernel K] :
    P.law x {w | endTime P U h A D w < ⊤} =
      P.law x (live (P.hit A) (P.hit D)) := by
  let L := live (P.hit A) (P.hit D)
  have he : MeasurableSet L := measurableSet_lt ha hf
  have hc' : (P.view x).Known (P.hit A) L := by
    simpa [L,live] using knows hs hd (P.adapted x) P.cad
      (MeasurableSet.univ : MeasurableSet (univ : Set (ℝ≥0∞ × S)))
  have hs' : AEMeasurable (shift P (P.hit A)) ((P.law x).restrict L) :=
    (P.markov x _ L hs hc' (fun _ hw => ne_top_of_lt hw)).2.1
  have hw : AEMeasurable (elapsed P U h A) ((P.law x).restrict L) :=
    (measured U h hm).comp_aemeasurable hs'
  have hu' := mean P x K U h hm hc hu hh hk ha hs hd hg
  have hf' := ae_lt_top' hw (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P.law x) L)) hu')
  apply measure_congr
  filter_upwards [(ae_restrict_iff' he).mp hf'] with w hw
  change (endTime P U h A D w < ⊤) = (P.hit A w < P.hit D w)
  by_cases h' : P.hit A w < P.hit D w
  · have hh' := ENNReal.add_ne_top.mpr ⟨ne_top_of_lt h',ne_top_of_lt (hw h')⟩
    simp [endTime,h',lt_top_iff_ne_top,hh']
  simp [endTime,h']

include hk hm hc hu hh ha hf hs hd hg in
theorem delay [IsMarkovKernel K] :
    let L := live (P.hit A) (P.hit D)
    (∫⁻ w in L,endTime P U h A D w ∂P.law x) ≤
      (∫⁻ w in L,P.hit A w ∂P.law x) + ENNReal.ofReal (h/c)*P.law x L := by
  let L := live (P.hit A) (P.hit D)
  have he : MeasurableSet L := measurableSet_lt ha hf
  have hh' : (∫⁻ w in L,endTime P U h A D w ∂P.law x) =
      ∫⁻ w in L,P.hit A w + elapsed P U h A w ∂P.law x := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem he] with w hw
    exact if_pos (show P.hit A w < P.hit D w from hw)
  rw [lintegral_add_left ha] at hh'
  exact hh'.le.trans (add_le_add le_rfl (mean P x K U h hm hc hu hh hk ha hs hd hg))

end RenewableSelfRevision.HistoricalTransitionAudit.Cycles
