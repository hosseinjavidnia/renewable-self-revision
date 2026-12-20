import RenewableSelfRevision.WitnessAudit.Support
noncomputable section
namespace RenewableSelfRevision.WitnessAudit.Joint
open MeasureTheory Ambient
open scoped ENNReal Fin.CommRing Fin.NatCast Classical
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q p a : ℝ} {μ : Measure X} {Y : Ω → X} {H : Ω → ℝ} {ν : X → Measure Ω}
  {f : Test X}
open ProbabilityTheory Set
open scoped NNReal

theorem plain (ha : 0 < a) :
    Driver (Measure.dirac ()) (fun _ => Measure.dirac ()) id (fun _ => a) := by
  refine ⟨measurable_id,measurable_const,fun _ => ha,?_,?_⟩
  · intro g _
    simp
  intro g _ x
  simp

theorem reflected {v : ℝ≥0} {L : ℝ} {M : ℝ → Measure Ω} {U : Ω → ℝ}
    (hL : 0 < L) (hv : 0 < v) (hu : Measurable U) (hh : Measurable H) (hp : ∀ w, 0 < H w)
    (law : ∀ x, (M x).map U = (gaussianReal x v).map (Reflection.face hL)) :
    Driver (volume.restrict (Icc 0 L)) M U H := by
  have he (g : ℝ → ℝ≥0∞) (hg : Measurable g) (x : ℝ) :
      (∫⁻ w, g (U w) ∂M x) = ∫⁻ z, g (Reflection.face hL z) ∂gaussianReal x v := by
    rw [←lintegral_map hg hu,law,lintegral_map hg (Reflection.measurable_face hL)]
  refine ⟨hu,hh,hp,?_,?_⟩
  · intro g hg
    simp_rw [he g hg]
    exact Reflection.uniform hL hv hg
  intro g hg x
  rw [he g hg]
  exact Reflection.conditional_zero hL hv hg x

/-- The probability of avoiding A forever, including the initial observation,
is zero from every state. The recursion comes from the one-step Markov law. -/
theorem avoidance [IsFiniteMeasure μ] (h : Driver μ ν Y H) (hq : 0 < q) (hp : 0 ≤ p)
    (hu : p < 1) (hf : Check f) (hb : ∀ j k x, f j k x ≤ 1)
    (hf' : Check (apply q p Y H ν f)) {A : ℕ → Phase → Set X}
    (ha : ∀ n i, MeasurableSet (A n i)) {j : ℕ} {k : Phase} (pos : μ (A j k) ≠ 0)
    (he : ∀ n i x, f n i x = if x ∈ A n i then 0 else apply q p Y H ν f n i x) :
    ∀ n i x, f n i x = 0 := by
  classical
  let g : Test X := fun n i => (A n i).indicator (apply q p Y H ν f n i)
  have hg : Check g := fun n i => (hf' n i).indicator (ha n i)
  have e : apply q p Y H ν f = fun n i x => f n i x + g n i x := by
    funext n i x
    rw [he n i x]
    by_cases h' : x ∈ A n i
    · simp [g,h']
    simp [g,h']
  have hi := invariant h hf hq.le hp hu.le
  rw [e,additive hf] at hi
  have hz : total q μ g = 0 := (ENNReal.add_right_inj (finite hq.le hb)).mp
    (hi.trans (add_zero _).symm)
  have hj := (total_zero hq hg).mp hz j k
  have hh := (lintegral_eq_zero_iff (hg j k)).mp hj
  obtain ⟨x,hx,hx'⟩ : ∃ x ∈ A j k, g j k x = 0 := by
    by_contra! hno
    apply pos
    change ∀ᵐ z ∂μ, g j k z = 0 at hh
    rw [ae_iff] at hh
    exact measure_mono_null (fun x hx' => hno x hx') hh
  have hg' : apply q p Y H ν f j k x = 0 := by simpa [g,hx] using hx'
  have ht := (equivalent h hq hu hf j k x).mp hg'
  intro n i y
  rw [he n i y,(equivalent h hq hu hf n i y).mpr ht]
  simp
end RenewableSelfRevision.WitnessAudit.Joint
