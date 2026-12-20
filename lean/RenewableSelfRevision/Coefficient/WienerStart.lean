import RenewableSelfRevision.Coefficient.StartDomain

/-!
# One section for every price, including boundary starts

A vanishing enlargement permits the positive-section form of minimax.
Compactness, upper semicontinuity and the decreasing-event limit then give the
closed-region statement without assigning any real logarithm to zero masses.
-/

namespace RenewableSelfRevision.Coefficient
open Filter Set MeasureTheory RenewableSelfRevision.Wiener RenewableSelfRevision.LogConcave
open scoped NNReal Topology

variable {ι E I F V : Type*} [Fintype I] [Fintype F] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (R : I ⊕ F → E →L[ℝ] ℝ) (Z : E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E)
    {G : Set (I ⊕ F → ℝ)} {T M ε δ : ℝ} {y : I → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Fintype I] [Fintype F] in
theorem mem_startDomain_of_pos (hT : 0 ≤ T) (h : 0 < sectionMass R Z L G T y) :
    y ∈ startDomain G := by
  by_contra hn
  have he : continuousEvent (uses R) G T y = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun w hw => hn ?_
    have hw₀ := hw 0 (left_mem_Icc.mpr hT)
    rw [mixedPath_zero (uses_zero R _)] at hw₀
    exact hw₀
  simp [sectionMass, he] at h

noncomputable def enlargedMass (G : Set (I ⊕ F → ℝ)) (T ε : ℝ) (y : I → ℝ) :=
  sectionMass R Z L (enlarged G ε) T (raiseStart ε y)

omit [Fintype I] [Fintype F] in
theorem enlargedMass_mono (hd : Downward G) (hc : IsClosed G) (h : δ ≤ ε) :
    enlargedMass R Z L G T δ y ≤ enlargedMass R Z L G T ε y :=
  weighted_event_mono (enlargedEvent_mono R hd h)
    (sectionEvent_measurable R (enlarged_down hd _) (fun _ hx => hx.1) (enlarged_closed hc _) _ _)
    (sectionEvent_measurable R (enlarged_down hd _) (fun _ hx => hx.1) (enlarged_closed hc _) _ _)
    (exp_mark_integrable Z L T) (fun _ => (Real.exp_pos _).le)

omit [Fintype I] [Fintype F] in
theorem enlargedMass_limit (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g) (hc : IsClosed G)
    {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (ha : Antitone e) (hl : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => enlargedMass R Z L G T (e n) y) atTop
      (𝓝 (sectionMass R Z L G T y)) := by
  unfold sectionMass
  rw [← enlargedEvent_limit R hd hn hc he hl]
  exact weighted_event_limit (A := fun n => enlargedEvent R G T (e n) y)
    (fun _ _ h => enlargedEvent_mono R hd (ha h))
    (fun _ => sectionEvent_measurable R (enlarged_down hd _) (fun _ hx => hx.1)
      (enlarged_closed hc _) _ _) (exp_mark_integrable Z L T)

omit [Fintype F] in
theorem enlargedMass_usc (hd : Downward G) (hc : IsClosed G) (T ε : ℝ) :
    UpperSemicontinuous (enlargedMass R Z L G T ε) :=
  (sectionMass_usc R Z L (enlarged_down hd _) (fun _ hx => hx.1)
    (enlarged_closed hc _) _).comp_continuous (raiseStart_continuous _)

variable [CompleteSpace E] [AddCommGroup V] [Module ℝ V]

theorem enlarged_common_start (P : V →ₗ[ℝ] (E →L[ℝ] ℝ))
    (hT : 0 ≤ T) (hG : Convex ℝ G) (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : IsCompact G) (hz : 0 ∈ G) (he : 0 < ε)
    (hm : ∀ v, Real.exp M ≤ sectionSup R (P v) L G T) :
    ∃ y ∈ startDomain G, ∀ v, Real.exp (M-ε) ≤ enlargedMass R (P v) L G T ε y := by
  have hc := hk.isClosed
  have hD := (startDomain_compact hk hd hn).image (raiseStart_continuous ε)
  have hcD := raiseStart_convex (startDomain_convex hG) ε
  have hh := wiener_common_start_positive R L P hT (enlarged_convex hG hd ε)
    (enlarged_down hd ε) (fun _ hx => hx.1) (enlarged_closed hc ε)
    (enlarged_zero hz he.le) hD hcD (M := M-ε) (by
      rintro v _ ⟨x,hx,rfl⟩
      exact sectionMass_pos R _ L (enlarged_down hd ε) (fun _ hx => hx.1) (enlarged_closed hc ε)
        he hT (enlarged_safe hn he.le hx)) (by
      intro v
      have hh := (Real.exp_lt_exp.mpr (sub_lt_self M he)).trans_le (hm v)
      unfold sectionSup at hh
      obtain ⟨x,hx⟩ := exists_lt_of_lt_ciSup hh
      have hx' := mem_startDomain_of_pos R (P v) L hT ((Real.exp_pos _).trans hx)
      refine ⟨raiseStart ε x, mem_image_of_mem _ hx', hx.le.trans ?_⟩
      have h := enlargedMass_mono R (P v) L (T := T) (y := x) hd hc he.le
      have hz' : enlargedMass R (P v) L G T 0 x = sectionMass R (P v) L G T x := by
        unfold enlargedMass sectionMass
        rw [← enlargedEvent_zero R hn]
        rfl
      exact hz'.symm.le.trans h)
  obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := hh
  exact ⟨x,hx,h⟩


/-- Exact minimax conclusion for the original compact convex set G, irrespective
of singularity, including empty index types and zero-mass sections. -/
theorem wiener_common_start (P : V →ₗ[ℝ] (E →L[ℝ] ℝ))
    (hT : 0 ≤ T) (hG : Convex ℝ G) (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : IsCompact G) (hz : 0 ∈ G)
    (hm : ∀ v, Real.exp M ≤ sectionSup R (P v) L G T) :
    ∃ y ∈ startDomain G, ∀ v, Real.exp M ≤ sectionMass R (P v) L G T y := by
  let e (n : ℕ) : ℝ := 1 / (n+1 : ℝ)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have ha : Antitone e := by
    intro m n h
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_right (by exact_mod_cast h) _)
  have hl : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose x hx hv using fun n =>
    enlarged_common_start R L P hT hG hd hn hk hz (he n) hm
  obtain ⟨y,hy,φ,hφ,hlim⟩ := (startDomain_compact hk hd hn).tendsto_subseq hx
  refine ⟨y,hy, fun v => ?_⟩
  have hh (n : ℕ) : Real.exp (M-e n) ≤ enlargedMass R (P v) L G T (e n) y := by
    have hc := (enlargedMass_usc R (P v) L hd hk.isClosed T (e n)).isClosed_preimage
      (Real.exp (M-e n))
    refine hc.mem_of_tendsto hlim ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k hkn
    exact ((Real.exp_le_exp.mpr (sub_le_sub_left (ha hkn) M)).trans (hv (φ k) v)).trans
      (enlargedMass_mono R (P v) L hd hk.isClosed (ha hkn))
  have hm' : Tendsto (fun n => Real.exp (M-e n)) atTop (𝓝 (Real.exp M)) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
      (tendsto_const_nhds (x := M) |>.sub hl)
  exact le_of_tendsto_of_tendsto hm'
    (enlargedMass_limit R (P v) L hd hn hk.isClosed (fun n => (he n).le) ha hl)
    (Eventually.of_forall hh)


end RenewableSelfRevision.Coefficient

