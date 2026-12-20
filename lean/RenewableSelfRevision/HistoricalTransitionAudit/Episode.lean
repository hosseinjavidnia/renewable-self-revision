import RenewableSelfRevision.HistoricalTransitionAudit.Disintegrate

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit
open EntranceAudit MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal Classical ProbabilityTheory

variable {S Ω : Type*} [MetricSpace S] [MeasurableSpace S] [MeasurableSpace Ω]
    (P : Process S Ω) (x : S) (A D R : Set S) (K : Kernel S Ω) (T : ℝ≥0∞) (E : Set Ω)

def witnessed := {w | P.hit A w ≤ T ∧ shift P (P.hit A) w ∈ E} ∩ live (P.hit A) (P.hit D)

def localScore (g : S → ℝ≥0∞) (z : ℝ≥0∞ × S) (w : Ω) : ℝ≥0∞ :=
  if P.hit A w < P.hit D w ∧ z.1 + P.hit A w ≤ T then
    g (P.Z w (P.hit A w).toReal) else 0

def chance (g : S → ℝ≥0∞) (z : ℝ≥0∞ × S) :=
  ∫⁻ w,localScore P A D T g z w ∂K z.2

variable [PolishSpace S] [BorelSpace S]
    {A D R E} (hk : ∀ s,K s=P.law s) (hm : Measurable (P.hit A))
    (hf : Measurable (P.hit D)) (hs : (P.view x).Down (P.hit A))
    (hd : (P.view x).Down (P.hit D))

include hm hf in
theorem seen {g : S → ℝ≥0∞} (hg : Measurable g) :
    Measurable (Function.uncurry (localScore P A D T g)) := by
  have he : Measurable (fun w => P.Z w (P.hit A w).toReal) :=
    (stopped hm P.state P.cad).snd
  apply Measurable.ite
  · exact ((measurableSet_lt hm hf).preimage measurable_snd).inter
      (measurableSet_le (measurable_fst.fst.add (hm.comp measurable_snd)) measurable_const)
  · exact (hg.comp he).comp measurable_snd
  exact measurable_const

include hk hm hf hs hd in
theorem atActivation (he : MeasurableSet E) :
    P.law x (witnessed P A D T E) =
      ∫⁻ w in live (P.hit A) (P.hit D),
        (if P.hit A w ≤ T then K (P.Z w (P.hit A w).toReal) E else 0) ∂P.law x := by
  let L : Set (ℝ≥0∞ × S) := {z | z.1 ≤ T}
  have hl : MeasurableSet L := measurableSet_le measurable_fst measurable_const
  have h := rectangle P x K hk hm hs hd hl he
  rw [Measure.restrict_apply' (show MeasurableSet (live (P.hit A) (P.hit D)) from measurableSet_lt hm hf),entrance,
    setLIntegral_map (f:=fun z : ℝ≥0∞ × S => K z.2 E) hl
      ((K.measurable_coe he).comp measurable_snd) (stopped hm P.state P.cad),
    ←lintegral_indicator ((stopped hm P.state P.cad) hl)] at h
  simpa only [witnessed,Set.indicator,Set.mem_preimage,L,stamp,Set.mem_setOf_eq,inter_def] using h

omit [PolishSpace S] [BorelSpace S] in
theorem after (h : A ⊆ R) (w : Ω) (hw : P.hit R w < P.hit D w) (g : S → ℝ≥0∞) :
    localScore P A D T g (stamp P.Z (P.hit R) w) (shift P (P.hit R) w) =
      (if P.hit A w < P.hit D w then
        if P.hit A w ≤ T then g (P.Z w (P.hit A w).toReal) else 0 else 0) := by
  have hh : P.hit R w ≤ P.hit A w := order h
  have hf := ne_top_of_lt hw
  have hx (B : Set S) (hb : P.hit R w ≤ P.hit B w) :
      P.hit B w = P.hit R w + P.hit B (shift P (P.hit R) w) := by
    have hu := offset (s:=(P.hit R w).toReal) (A:=B) (z:=P.Z w)
      ENNReal.toReal_nonneg (by rw [ENNReal.ofReal_toReal hf];exact hb)
      (P.shift w _ · ENNReal.toReal_nonneg)
    rwa [ENNReal.ofReal_toReal hf] at hu
  have ha := hx A hh
  have hd := hx D hw.le
  have he : P.hit A w < P.hit D w ↔
      P.hit A (shift P (P.hit R) w) < P.hit D (shift P (P.hit R) w) := by
    rw [ha,hd,ENNReal.add_lt_add_iff_left hf]
  simp only [localScore,he,stamp,←ha]
  split
  · rename_i h'
    rw [if_pos h'.1,if_pos h'.2]
    have hn := ne_top_of_lt h'.1
    have hu : (P.hit A w).toReal =
        (P.hit R w).toReal + (P.hit A (shift P (P.hit R) w)).toReal := by
      rw [ha,ENNReal.toReal_add hf hn]
    rw [hu]
    exact congrArg g (P.shift w _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  rename_i h'
  split
  · rename_i h''
    rw [if_neg (fun ht => h' ⟨h'',ht⟩)]
  rfl

end RenewableSelfRevision.HistoricalTransitionAudit
