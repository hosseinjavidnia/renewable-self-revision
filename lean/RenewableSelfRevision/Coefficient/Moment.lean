import RenewableSelfRevision.Coefficient.PressureLimit

/-!
# Upper semicontinuity in starts and log convexity in terminal price

Upper semicontinuity applies to all masses, including zero sections.
For log convexity, normalize each of two exponential weights by its mass,
apply convexity of the exponential to their logarithms, and integrate.
-/

namespace RenewableSelfRevision.Coefficient
open Filter Set MeasureTheory RenewableSelfRevision.Wiener RenewableSelfRevision.LogConcave
open scoped NNReal Topology

section Abstract

variable {X Ω V : Type*} [TopologicalSpace X] [SequentialSpace X]
    [MeasurableSpace Ω] {μ : Measure Ω}

theorem mass_usc {A : X → Set Ω} (ha : ∀ ω, IsClosed {x | ω ∈ A x})
    (hm : ∀ x, MeasurableSet (A x)) {g : Ω → ℝ} (hi : Integrable g μ)
    (hg : ∀ ω, 0 ≤ g ω) :
    UpperSemicontinuous fun x => ∫ ω, (A x).indicator g ω ∂μ := by
  refine upperSemicontinuous_iff_isClosed_preimage.mpr fun a => IsSeqClosed.isClosed ?_
  intro u x hu hx
  let B (n : ℕ) := ⋃ k ≥ n, A (u k)
  have hB (n : ℕ) : MeasurableSet (B n) := MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => hm _
  have hb : Antitone B :=
    fun _ _ h => iUnion₂_mono' fun k hk => ⟨k, h.trans hk, Subset.rfl⟩
  have he : (⋂ n, B n) ⊆ A x := by
    intro ω hω
    by_contra hn
    obtain ⟨n,h⟩ := eventually_atTop.mp (hx.eventually ((ha ω).isOpen_compl.mem_nhds hn))
    obtain ⟨k,hk,hk'⟩ := mem_iUnion₂.mp (mem_iInter.mp hω n)
    exact h k hk hk'
  refine le_trans ?_ (weighted_event_mono he (MeasurableSet.iInter hB) (hm x) hi hg)
  refine ge_of_tendsto (weighted_event_limit hb hB hi) (Eventually.of_forall fun n => ?_)
  exact le_trans (hu n) (weighted_event_mono (subset_iUnion₂ (s := fun k _ => A (u k)) n le_rfl)
    (hm _) (hB n) hi hg)

variable [AddCommGroup V] [Module ℝ V]

theorem log_mass_convex (A : Set Ω) (Z : V → Ω → ℝ)
    (hZ : ∀ v w : V, ∀ a b : ℝ, ∀ ω, Z (a • v + b • w) ω = a * Z v ω + b * Z w ω)
    (hi : ∀ v, Integrable (A.indicator (fun ω => Real.exp (Z v ω))) μ)
    (hp : ∀ v, 0 < ∫ ω, A.indicator (fun p => Real.exp (Z v p)) ω ∂μ) :
    ConvexOn ℝ univ fun v =>
      Real.log (∫ ω, A.indicator (fun p => Real.exp (Z v p)) ω ∂μ) := by
  let f (v : V) := A.indicator (fun p => Real.exp (Z v p))
  let m (v : V) := ∫ ω, f v ω ∂μ
  refine ⟨convex_univ, fun v _ w _ a b ha hb hab => ?_⟩
  let d := a * Real.log (m v) + b * Real.log (m w)
  let r := a • v + b • w
  have h (ω : Ω) : f r ω / Real.exp d ≤ a * (f v ω / m v) + b * (f w ω / m w) := by
    by_cases hw : ω ∈ A
    · simp only [f, indicator_of_mem hw]
      have hconv := convexOn_exp.2
        (mem_univ (Z v ω - Real.log (m v))) (mem_univ (Z w ω - Real.log (m w))) ha hb hab
      rw [← Real.exp_sub, show Z r ω - d =
        a * (Z v ω - Real.log (m v)) + b * (Z w ω - Real.log (m w)) by
          unfold r d; rw [hZ]; ring]
      simpa only [smul_eq_mul, Real.exp_sub, Real.exp_log (show 0 < m v from hp v),
        Real.exp_log (show 0 < m w from hp w)] using hconv
    · simp [f, hw]
  have h₁ : Integrable (fun ω => f v ω / m v) μ := (hi v).div_const _
  have h₂ : Integrable (fun ω => f w ω / m w) μ := (hi w).div_const _
  have h₃ : Integrable (fun ω => f r ω / Real.exp d) μ := (hi r).div_const _
  have h₄ := integral_mono h₃ ((h₁.const_mul a).add (h₂.const_mul b)) h
  simp only [Pi.add_apply, integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul,
    integral_div] at h₄
  change m r / Real.exp d ≤ a * (m v / m v) + b * (m w / m w) at h₄
  rw [div_self (hp v).ne', div_self (hp w).ne', mul_one, mul_one, hab] at h₄
  exact (Real.log_le_iff_le_exp (hp r)).mpr ((div_le_one (Real.exp_pos _)).mp h₄)

end Abstract

variable {ι E I F V : Type*} [Fintype I] [Fintype F] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (R : I ⊕ F → E →L[ℝ] ℝ) (Z : E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E)
    {G : Set (I ⊕ F → ℝ)} {T : ℝ} {D : Set (I → ℝ)}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Fintype I] [Fintype F] in
theorem sectionEvent_measurable (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (T : ℝ) (y : I → ℝ) :
    MeasurableSet (continuousEvent (uses R) G T y) :=
  ((continuousEvent_closed R hd hn hc T).preimage
    (continuous_const.prodMk continuous_id (f := fun _ => y))).measurableSet

omit [Fintype F] in
theorem sectionMass_usc (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (T : ℝ) :
    UpperSemicontinuous (sectionMass R Z L G T) :=
  mass_usc (fun w => (continuousEvent_closed R hd hn hc T).preimage
    (continuous_id.prodMk (continuous_const (y := w))))
      (sectionEvent_measurable R hd hn hc T) (exp_mark_integrable Z L T)
      (fun _ => (Real.exp_pos _).le)

omit [Fintype F] in
theorem sectionMass_log_usc (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (T : ℝ) (hp : ∀ y ∈ D, 0 < sectionMass R Z L G T y) :
    UpperSemicontinuous fun y : D => Real.log (sectionMass R Z L G T y.val) := by
  intro y t ht
  have hh := (Real.log_lt_iff_lt_exp (hp y.val y.property)).mp ht
  have hs := (sectionMass_usc R Z L hd hn hc T).comp_continuous
    (continuous_subtype_val (p := fun y => y ∈ D))
  filter_upwards [hs y _ hh] with x hx
  exact (Real.log_lt_iff_lt_exp (hp x.val x.property)).mpr hx

variable [AddCommGroup V] [Module ℝ V]

omit [Fintype I] [Fintype F] in
theorem sectionMass_log_convex (P : V →ₗ[ℝ] (E →L[ℝ] ℝ)) (hd : Downward G)
    (hn : ∀ g ∈ G, 0 ≤ g) (hc : IsClosed G) {y : I → ℝ}
    (hp : ∀ v, 0 < sectionMass R (P v) L G T y) :
    ConvexOn ℝ univ fun v => Real.log (sectionMass R (P v) L G T y) := by
  refine log_mass_convex (continuousEvent (uses R) G T y) (fun v => mark (P v) T)
    ?_ (fun v => sectionWeight_integrable R (P v) L hd hn hc T y) hp
  intro v w a b ω
  simp [mark]

theorem wiener_common_start_positive (P : V →ₗ[ℝ] (E →L[ℝ] ℝ))
    (hT : 0 ≤ T) (hG : Convex ℝ G) (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hz : 0 ∈ G) (hD : IsCompact D) (hD' : Convex ℝ D)
    (hp : ∀ v, ∀ y ∈ D, 0 < sectionMass R (P v) L G T y) {M : ℝ}
    (hm : ∀ v, ∃ y ∈ D, Real.exp M ≤ sectionMass R (P v) L G T y) :
    ∃ y ∈ D, ∀ v, Real.exp M ≤ sectionMass R (P v) L G T y := by
  let f (y : I → ℝ) (v : V) := Real.log (sectionMass R (P v) L G T y)
  have he (v : V) : ∃ y ∈ D, M ≤ f y v := by
    obtain ⟨y,hy,hw⟩ := hm v
    exact ⟨y,hy,(Real.le_log_iff_exp_le (hp v y hy)).mpr hw⟩
  obtain ⟨y,hy,h⟩ := common_start (f := f) hD
    (fun v => sectionMass_log_usc R (P v) L hd hn hc T (hp v))
    (fun v => wiener_log_concave R (P v) L hT hG hc hd hn hz hD' (hp v))
    (fun y hy => sectionMass_log_convex R L P hd hn hc (fun v => hp v y hy)) he
  exact ⟨y,hy,fun v => (Real.le_log_iff_exp_le (hp v y hy)).mp (h v)⟩


end RenewableSelfRevision.Coefficient
