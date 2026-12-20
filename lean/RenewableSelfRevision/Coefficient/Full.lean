import RenewableSelfRevision.Coefficient.Projected
import RenewableSelfRevision.Coefficient.UniformPressure
import RenewableSelfRevision.Upper.Bridge

/-!
# All-reflected survival versus an artificial section

A terminal price differing only by a linear functional of the forced
displacement changes any section weight by at most a fixed multiplicative
factor. On a section the physical process from full always survives.
-/

namespace RenewableSelfRevision.Coefficient
open Filter Set MeasureTheory RenewableSelfRevision.Wiener RenewableSelfRevision.LogConcave RenewableSelfRevision.Upper
open scoped NNReal Topology

variable {ι E I F : Type*} [Fintype I] [Fintype F] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : I ⊕ F → E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E)
    {G : Set (I ⊕ F → ℝ)} {T γ : ℝ} {a : (I → ℝ) →ₗ[ℝ] ℝ}
    {Z Z' : E →L[ℝ] ℝ}

noncomputable abbrev allMass (G : Set (I ⊕ F → ℝ)) (Z : E →L[ℝ] ℝ) :=
  fullMass (ContinuousLinearMap.pi R) G L Z

noncomputable abbrev allPressure (G : Set (I ⊕ F → ℝ)) (Z : E →L[ℝ] ℝ) :=
  fullPressure (ContinuousLinearMap.pi R) G L Z

omit [Fintype I] [Fintype F] in
theorem ready_full_eq (G : Set (I ⊕ F → ℝ)) (T : ℝ) (y : Empty → ℝ) :
    continuousEvent (uses (resources (ContinuousLinearMap.pi R))) (region G) T y =
      ready R G T 0 := by
  ext w
  have he (t : ℝ) :
      (fun j => mixedPath y (uses (resources (ContinuousLinearMap.pi R)) w) t (.inr j)) =
        physical R 0 w t := by
    ext i
    cases i <;> rfl
  change (∀ t ∈ Icc 0 T, (fun j =>
    mixedPath y (uses (resources (ContinuousLinearMap.pi R)) w) t (.inr j)) ∈ G) ↔ _
  simp only [he]
  rfl

omit [Fintype I] [Fintype F] in
theorem allMass_integral (G : Set (I ⊕ F → ℝ)) (T : ℝ) (Z : E →L[ℝ] ℝ) :
    allMass R L G Z T =
      ∫ w, (ready R G T 0).indicator (fun p => Real.exp (mark Z T p)) w ∂law L := by
  rw [allMass, fullMass, sectionSup, ciSup_unique, sectionMass, ready_full_eq R]

omit [Fintype I] [Fintype F] in
theorem section_ready_full (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g) (hT : 0 ≤ T)
    (x : I → ℝ) {w : C(ℝ≥0,E)} (hw : w ∈ continuousEvent (uses R) G T x) :
    w ∈ ready R G T 0 := by
  have hh := (section_ready R hn 0 hT x hw).1
  have hz := hn _ (hw 0 (left_mem_Icc.mpr hT))
  rw [mixedPath_zero (uses_zero R _)] at hz
  intro t ht
  refine hd _ (hh t ht) _ (physical_nonneg R _ _ ht.1) (fun i => ?_)
  exact reflected_mono (useHistory_bdd R w t i)
    (show Sum.elim (0 : I → ℝ) (fun _ : F => 0) i ≤ Sum.elim x (fun _ => 0) i from
      by cases i <;> exact hz _) _

omit [Fintype F] in
theorem start_price_bound (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : IsCompact G) (a : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ B, ∀ x ∈ startDomain G, |a x| ≤ B :=
  (startDomain_compact hk hd hn).exists_bound_of_continuousOn
    a.continuous_of_finiteDimensional.continuousOn

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [Fintype I] [Fintype F] in
theorem mark_difference (h : ∀ v, Z (L v) = Z' (L v) + a (forcedObs R (L v))) (T : ℝ) :
    ∀ᵐ w ∂law L, mark Z T w = mark Z' T w + a (displacement R w T) := by
  filter_upwards [starts_zero L, in_carrier L T.toNNReal] with w hw hw'
  obtain ⟨v,hv⟩ := hw'
  change L v = w T.toNNReal at hv
  change Z (w T.toNNReal - w 0) =
    Z' (w T.toNNReal - w 0) + a (forcedObs R (w T.toNNReal - w 0))
  rw [hw, sub_zero, ← hv]
  exact h v

theorem allMass_section_bound (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hT : 0 ≤ T)
    (h : ∀ v, Z (L v) = Z' (L v) + a (forcedObs R (L v)))
    {B : ℝ} (hb : ∀ x ∈ startDomain G, |a x| ≤ B) :
    sectionSup R Z' L G T ≤ Real.exp (2*B) * allMass R L G Z T := by
  rw [allMass_integral R L, ← integral_const_mul]
  have hi := ((exp_mark_integrable Z L T).indicator
    (ready_closed R hc T 0).measurableSet).const_mul (Real.exp (2*B))
  refine ciSup_le fun x => integral_mono_ae
    (sectionWeight_integrable R Z' L hd hn hc _ _) hi ?_
  filter_upwards [mark_difference R L h T] with w hw
  by_cases hh : w ∈ continuousEvent (uses R) G T x
  · have hh' := section_ready_full R hd hn hT x hh
    have hz := hh 0 (left_mem_Icc.mpr hT)
    rw [mixedPath_zero (uses_zero R _)] at hz
    have hx : x + displacement R w T ∈ startDomain G := by
      have hy := hh T (right_mem_Icc.mpr hT)
      refine hd _ hy _ ?_ ?_
      · rintro (i|j)
        · exact hn _ hy (.inl i)
        · exact le_rfl
      · rintro (i|j)
        · exact le_rfl
        · exact hn _ hy (.inr j)
    have h₀ := hb x hz
    have h₁ := hb _ hx
    rw [map_add] at h₁
    simp only [indicator_of_mem hh, indicator_of_mem hh', hw,
      ← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp h₀).2, (abs_le.mp h₁).1]
  · rw [indicator_of_notMem hh]
    exact mul_nonneg (Real.exp_pos _).le (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)



theorem allMass_penalty_bound (hd : Downward G) (hc : IsClosed G) (ha : StrictWeight a)
    (n : ℕ) (hT : 0 ≤ T)
    (h : ∀ v, Z (L v) = Z' (L v) + (n:ℝ) * a (forcedObs R (L v)))
    {B : ℝ} (hb : ∀ x ∈ startDomain G, |a x| ≤ B) :
    allMass R L G Z T ≤ Real.exp (n*B) * ∫ w, penalized R Z' G a n T 0 w ∂law L := by
  rw [allMass_integral R L, ← integral_const_mul]
  have hi := ((exp_mark_integrable Z L T).indicator
    (ready_closed R hc T 0).measurableSet)
  refine integral_mono_ae hi ((penalized_integrable R Z' L hc ha n hT 0).const_mul _) ?_
  have h' := mark_difference R L (a := (n:ℝ) • a) (Z := Z) (Z' := Z') h T
  filter_upwards [h'] with w hw
  change mark Z T w = mark Z' T w + (n:ℝ) * a (displacement R w T) at hw
  by_cases hh : w ∈ ready R G T 0
  · have hh' := (abs_le.mp (hb _ (endpoint_mem R hd hT hh))).2
    simp only [penalized, penalizedWeight, indicator_of_mem hh, hw, ← Real.exp_add,
      Real.exp_le_exp, spill, map_sub, zero_add]
    linarith only [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg (α := ℝ) n)]
  · simp [penalized, penalizedWeight, hh]

variable [CompleteSpace E]

theorem pressure_le_all (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : IsCompact G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G)
    (h : ∀ v, Z (L v) = Z' (L v) + a (forcedObs R (L v))) :
    pressure R Z' L G ≤ allPressure R L G Z := by
  obtain ⟨B,hb⟩ := start_price_bound hd hn hk a
  have hc := hk.isClosed
  have h₁ := pressure_tendsto R Z' L hd hn hc hγ hg
  have h₂ := full_limit (ContinuousLinearMap.pi R) G L Z hd hn hc hγ hg
  have h₃ : Tendsto (fun t : ℝ => 2*B/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₄ := h₃.add h₂
  rw [zero_add] at h₄
  refine le_of_tendsto_of_tendsto h₁ h₄ ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have hp := full_pos (ContinuousLinearMap.pi R) G L Z hd hn hc hγ hg ht.le
  have hh := Real.log_le_log (sectionSup_pos R Z' L hd hn hc hγ hg ht.le)
    (allMass_section_bound R L hd hn hc ht.le h hb)
  rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at hh
  exact (div_le_div_of_nonneg_right hh ht.le).trans_eq (add_div _ _ _)

theorem pressure_all_bddBelow {V : Type*} (P : V → E →L[ℝ] ℝ)
    (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    BddBelow (range fun v => allPressure R L G (P v)) :=
  pressure_bddBelow (resources (ContinuousLinearMap.pi R)) L P
    (region_down G hd) (region_nonneg G hn) (region_closed G hc) hγ hg



/-- A fixed endpoint factor disappears after arbitrarily many complete blocks. -/
theorem allPressure_of_iterate (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G)
    (hT : 0 < T) {c M : ℝ} (hm : 0 < M)
    (h : ∀ k : ℕ, allMass R L G Z (k*T) ≤ Real.exp c * M^k) :
    allPressure R L G Z ≤ Real.log M / T := by
  by_contra! hgt
  have hh := (div_lt_iff₀ hT).mp hgt
  obtain ⟨k,hk⟩ := exists_nat_gt
    (max (c / (allPressure R L G Z * T - Real.log M)) 0)
  have hk₀ := (max_lt_iff.mp hk).2
  have hk' := (div_lt_iff₀ (sub_pos.mpr hh)).mp (max_lt_iff.mp hk).1
  have ht := mul_pos hk₀ hT
  have hp := full_pos (ContinuousLinearMap.pi R) G L Z hd hn hc hγ hg ht.le
  have hlog := Real.log_le_log hp (h k)
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hm _).ne', Real.log_exp,
    Real.log_pow] at hlog
  have hpr : allPressure R L G Z ≤ Real.log (allMass R L G Z (k*T)) / (k*T) :=
    pressure_le (resources (ContinuousLinearMap.pi R)) Z L
      (region_down G hd) (region_nonneg G hn) (region_closed G hc) hγ hg ht
  have hu := ((le_div_iff₀ ht).mp hpr).trans hlog
  linarith only [hk',hu]

theorem allPressure_penalty (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hk : IsCompact G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G)
    (ha : StrictWeight a) (hT : 0 < T) (Z' : E →L[ℝ] ℝ)
    {M : ℝ} (hm : sectionSup R Z' L G T < M) :
    ∀ᶠ n : ℕ in atTop, ∀ Z : E →L[ℝ] ℝ,
      (∀ v, Z (L v) = Z' (L v) + (n:ℝ) * a (forcedObs R (L v))) →
      allPressure R L G Z ≤ Real.log M / T := by
  obtain ⟨B,hb⟩ := start_price_bound hd hn hk a
  have hm₀ := (sectionSup_nonneg R Z' L G hT.le).trans_lt hm
  filter_upwards [penalized_eventually R Z' L hd hn hk ha hT.le hm] with n hh
  intro Z hZ
  refine allPressure_of_iterate R L hd hn hk.isClosed hγ hg hT (c := n*B) hm₀ ?_
  intro k
  exact (allMass_penalty_bound R L hd hk.isClosed ha n (mul_nonneg (Nat.cast_nonneg k)
    hT.le) hZ hb).trans (mul_le_mul_of_nonneg_left
      (penalized_iterate R Z' L hd hk.isClosed ha n hT.le 0 hm₀.le
        (fun y hy => (hh y hy).le) k) (Real.exp_pos _).le)


end RenewableSelfRevision.Coefficient
