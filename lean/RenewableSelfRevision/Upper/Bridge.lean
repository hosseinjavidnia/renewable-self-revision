import RenewableSelfRevision.Upper.Reflection
import RenewableSelfRevision.Coefficient.PressureLimit

/-! All resources reflect in the upper problem. The forced-coordinate
summand of the general pressure construction is therefore empty. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov.Law MeasureTheory Coefficient LogConcave Filter Topology
open scoped NNReal
variable {ι κ E : Type*} [Fintype κ] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} (X : E →L[ℝ] (κ → ℝ)) (G : Set (κ → ℝ))

def resources : Empty ⊕ κ → E →L[ℝ] ℝ
  | .inl i => nomatch i
  | .inr j => (ContinuousLinearMap.proj j).comp X

def region : Set (Empty ⊕ κ → ℝ) :=
  {y | (fun j => y (.inr j)) ∈ G}

omit [Fintype κ] in
theorem region_closed (hc : IsClosed G) : IsClosed (region G) :=
  hc.preimage (continuous_pi fun j => continuous_apply (Sum.inr j : Empty ⊕ κ))

omit [Fintype κ] in
theorem region_down (hd : Downward G) : Downward (region G) :=
  fun _ hx _ hy le => hd _ hx _ (fun j => hy (.inr j)) (fun j => le (.inr j))

omit [Fintype κ] in
theorem region_nonneg (hn : ∀ y ∈ G, 0 ≤ y) : ∀ y ∈ region G, 0 ≤ y := by
  rintro y hy (i|j)
  · exact i.elim
  · exact hn _ hy j

theorem window_use {w : C(ℝ≥0,E)} (hw : w 0 = 0) (t : Time T) (j : κ) :
    Wiener.project X T (Wiener.restrictPath T w) t j =
      uses (resources X) w t (.inr j) := by
  simp [uses,resources,hw,Real.toNNReal_of_nonneg t.property.1,
    Wiener.project,Wiener.restrictPath,Wiener.timePoint]

theorem prefix_range {w : C(ℝ≥0,E)} (hw : w 0 = 0) (t : Time T) (j : κ) :
    Set.range (fun s : Set.Iic t => Wiener.project X T (Wiener.restrictPath T w) s.val j) =
      (fun r => uses (resources X) w r (.inr j)) '' Set.Icc (0:ℝ) t.val := by
  ext a
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s.val.val,⟨s.val.property.1,s.property⟩,(window_use X hw s.val j).symm⟩
  · rintro ⟨s,hs,rfl⟩
    let u : Time T := ⟨s,hs.1,hs.2.trans t.property.2⟩
    exact ⟨⟨u,show u ≤ t from hs.2⟩,window_use X hw u j⟩

theorem window_reflection {w : C(ℝ≥0,E)} (hw : w 0 = 0) (t : Time T)
    (y : Empty → ℝ) :
    Wiener.reflectionAt 0 (Wiener.project X T (Wiener.restrictPath T w)) t =
      fun j => mixedPath y (uses (resources X) w) t.val (.inr j) := by
  funext j
  rw [Wiener.reflectionAt,prefix_range X hw,window_use X hw]
  rfl

theorem window_event {w : C(ℝ≥0,E)} (hw : w 0 = 0) (y : Empty → ℝ) :
    Wiener.restrictPath T w ∈ Wiener.project X T ⁻¹' Wiener.reflectedEvent T G 0 ↔
      w ∈ continuousEvent (uses (resources X)) (region G) T y := by
  constructor
  · intro h t ht
    have e := h (⟨t,ht⟩ : Time T)
    rw [window_reflection X hw _ y] at e
    exact e
  · intro h t
    rw [window_reflection X hw _ y]
    exact h t.val t.property

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (L : (ι → ℝ) →L[ℝ] E) (g : E →L[ℝ] ℝ)

theorem brownian_section (ht : 0 ≤ T) (hc : IsClosed G) (y : Empty → ℝ) :
    brownianMass L ht X g G = sectionMass (resources X) g L (region G) T y := by
  have ha := (Wiener.project_continuous X T).measurable
    (Wiener.reflected_closed T hc 0).measurableSet
  rw [brownianMass,Wiener.window,← integral_indicator ha,
    integral_map (Wiener.restrictPath_measurable T).aemeasurable
      ((Wiener.terminal_measurable ht g).indicator ha).aestronglyMeasurable,sectionMass]
  refine integral_congr_ae ?_
  filter_upwards [Wiener.starts_zero L] with w hw
  have e := window_event (T:=T) X G hw y
  by_cases h : w ∈ continuousEvent (uses (resources X)) (region G) T y
  · simp only [Set.indicator_of_mem h,Set.indicator_of_mem (e.mpr h)]
    simp [mark,hw,Real.toNNReal_of_nonneg ht,Wiener.terminalWeight,
      Wiener.lastTime,Wiener.restrictPath,Wiener.timePoint]
  · simp only [Set.indicator_of_notMem h,Set.indicator_of_notMem (mt e.mp h)]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
def fullMass (T : ℝ) := sectionSup (resources X) g L (region G) T

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
def fullPressure := pressure (resources X) g L (region G)

theorem full_eq (ht : 0 ≤ T) (hc : IsClosed G) :
    fullMass X G L g T = brownianMass L ht X g G := by
  rw [fullMass,sectionSup,ciSup_unique,brownian_section X G L g ht hc default]
  rfl

variable [CompleteSpace E]
theorem full_pos (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y) (hc : IsClosed G)
    {γ : ℝ} (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) (ht : 0 ≤ T) :
    0 < fullMass X G L g T :=
  sectionSup_pos (resources X) g L (region_down G hd) (region_nonneg G hn)
    (region_closed G hc) hγ hg ht

theorem full_limit (hd : Downward G) (hn : ∀ y ∈ G, 0 ≤ y) (hc : IsClosed G)
    {γ : ℝ} (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    Tendsto (fun t => Real.log (fullMass X G L g t) / t) atTop (𝓝 (fullPressure X G L g)) :=
  pressure_tendsto (resources X) g L (region_down G hd) (region_nonneg G hn)
    (region_closed G hc) hγ hg

end RenewableSelfRevision.Upper
