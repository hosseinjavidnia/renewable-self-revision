import RenewableSelfRevision.Service.Optimize

/-! The strict ceiling is the existence of a single upper bound less
than one throughout the history. Compactness makes this the strict
supremum convention. Rational widths give a measurable event. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov.Law MeasureTheory Coefficient Upper Joint Filter Topology
open scoped NNReal
variable {ι κ E : Type*} [Fintype κ] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (X : E →L[ℝ] (κ → ℝ)) (L : (ι → ℝ) →L[ℝ] E)
  {T b : ℝ}

def box (κ : Type*) := Set.Icc (0:κ → ℝ) (fun _ => 1)

omit [Fintype κ] in
theorem box_down : Downward (box κ) :=
  fun _ hy _ hx le => ⟨hx,le.trans hy.2⟩

omit [Fintype κ] in
theorem box_geometry : Geometry (box κ) 1 :=
  ⟨convex_Icc ..,box_down,⟨fun _ => zero_le_one,le_rfl⟩,
    fun _ hy => hy.2,fun _ hy => hy.1,one_pos,isCompact_Icc⟩

def strictEvent (T : ℝ) :=
  {w : C(Time T,E) | ∃ b : ℝ, b < 1 ∧ ∀ t j,
    Wiener.reflectionAt 0 (Wiener.project X T w) t j ≤ b}

def closedEvent (T : ℝ) (b : ℝ) :=
  Wiener.project X T ⁻¹' Wiener.reflectedEvent T (dilate b (box κ)) 0

theorem closed_iff (hb : 0 < b) (w : C(Time T,E)) :
    w ∈ closedEvent X T b ↔
      ∀ t j, Wiener.reflectionAt 0 (Wiener.project X T w) t j ≤ b := by
  constructor
  · intro h t j
    have e : b⁻¹ * Wiener.reflectionAt 0 (Wiener.project X T w) t j ≤ 1 := (h t).2 j
    simpa using (inv_mul_le_iff₀ hb).mp e
  · intro h t
    refine ⟨fun j => mul_nonneg (inv_pos.mpr hb).le (Upper.reflection_nn _ _ j),?_⟩
    exact fun j => (inv_mul_le_iff₀ hb).mpr (by simpa using h t j)

theorem closed_sub (hb : 0 < b) (hb' : b < 1) :
    closedEvent X T b ⊆ strictEvent X T :=
  fun w hw => ⟨b,hb',(closed_iff X hb w).mp hw⟩

theorem strict_sub :
    strictEvent X T ⊆ Wiener.project X T ⁻¹' Wiener.reflectedEvent T (box κ) 0 := by
  rintro w ⟨b,hb,h⟩ t
  exact ⟨Upper.reflection_nn _ _,fun j => (h t j).trans hb.le⟩

theorem strict_measurable (T : ℝ) : MeasurableSet (strictEvent X T) := by
  have he : strictEvent X T =
      ⋃ q : ℚ, ⋃ (_ : 0 < (q:ℝ)), ⋃ (_ : (q:ℝ) < 1), closedEvent X T q := by
    ext w
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨r,hr,h⟩
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt zero_lt_one hr)
      rw [max_lt_iff] at hq
      exact ⟨q,hq.1,hq',(closed_iff X hq.1 w).mpr (fun t j => (h t j).trans hq.2.le)⟩
    · rintro ⟨q,hq,hq',h⟩
      exact closed_sub X hq hq' h
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    (Wiener.project_continuous X T).measurable
      (Wiener.reflected_closed T (dilate_closed box_geometry.compact.isClosed) 0).measurableSet

def strictMass (T : ℝ) := (Wiener.window L T).real (strictEvent X T)

def chi := ⨆ t : Set.Ioi (0 : ℝ), -Real.log (strictMass X L t.val) / t.val

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E]

omit [CompleteSpace E] in
theorem zero_mass {G : Set (κ → ℝ)} (hc : IsClosed G) (ht : 0 ≤ T) :
    fullMass X G L 0 T = (Wiener.window L T).real
      (Wiener.project X T ⁻¹' Wiener.reflectedEvent T G 0) := by
  rw [full_eq X G L 0 ht hc,brownianMass]
  simp only [Wiener.terminalWeight,ContinuousLinearMap.zero_apply,
    Real.exp_zero,setIntegral_const,smul_eq_mul,mul_one]

omit [CompleteSpace E] in
theorem strict_sandwich (ht : 0 ≤ T) (hb : 0 < b) (hb' : b < 1) :
    fullMass X (dilate b (box κ)) L 0 T ≤ strictMass X L T ∧
      strictMass X L T ≤ fullMass X (box κ) L 0 T := by
  rw [zero_mass X L (dilate_closed box_geometry.compact.isClosed) ht,
    zero_mass X L box_geometry.compact.isClosed ht]
  exact ⟨measureReal_mono (closed_sub X hb hb'),measureReal_mono (strict_sub X)⟩

theorem small_pos (ht : 0 ≤ T) (hb : 0 < b) :
    0 < fullMass X (dilate b (box κ)) L 0 T := by
  have h := box_geometry (κ:=κ)
  have he : (fun _ : κ => b) ∈ dilate b (box κ) := by
    rw [dilate_image hb]
    exact ⟨_,h.box,by ext; simp⟩
  exact full_pos X _ L 0 (dilate_down hb h.down) (dilate_nonneg hb h.nn)
    (dilate_closed h.compact.isClosed) hb he ht

theorem strict_pos (ht : 0 ≤ T) : 0 < strictMass X L T :=
  (small_pos X L ht (b:=1/2) (by norm_num)).trans_le
    (strict_sandwich X L ht (by norm_num) (by norm_num)).1

theorem small_bound (ht : 0 < T) (hb : 0 < b) (hb' : b < 1) :
    fullPressure X (box κ) L 0 / b^2 ≤ Real.log (strictMass X L T) / T := by
  have h := box_geometry (κ:=κ)
  have he : (fun _ : κ => b) ∈ dilate b (box κ) := by
    rw [dilate_image hb]
    exact ⟨_,h.box,by ext; simp⟩
  have hi : fullPressure X (dilate b (box κ)) L 0 ≤
      Real.log (fullMass X (dilate b (box κ)) L 0 T) / T :=
    pressure_le _ _ _ (region_down _ (dilate_down hb h.down))
      (region_nonneg _ (dilate_nonneg hb h.nn))
      (region_closed _ (dilate_closed h.compact.isClosed)) hb he ht
  rw [pressure_scale hb X _ L _ h.down h.nn h.compact.isClosed h.pos h.box,smul_zero] at hi
  exact hi.trans (div_le_div_of_nonneg_right
    (Real.log_le_log (small_pos X L ht.le hb) (strict_sandwich X L ht.le hb hb').1) ht.le)

theorem strict_bound (ht : 0 < T) :
    fullPressure X (box κ) L 0 ≤ Real.log (strictMass X L T) / T := by
  let c := fullPressure X (box κ) L 0
  have h : ContinuousAt (fun b : ℝ => c/b^2) 1 :=
    continuousAt_const.div (continuousAt_id.pow 2) (by norm_num)
  have h' : Tendsto (fun b : ℝ => c/b^2) (𝓝[<] 1) (𝓝 c) := by
    simpa using (h.continuousWithinAt (s:=Set.Iio 1)).tendsto
  apply le_of_tendsto h'
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)] with b hb hb'
  exact small_bound X L ht hb' hb

end RenewableSelfRevision.Service
