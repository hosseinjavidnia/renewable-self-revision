import RenewableSelfRevision.LogConcave.Wiener
import RenewableSelfRevision.Wiener.Splice

/-!
# Submultiplication for weighted reflected survival

The section supremum ranges over all starts of the forced coordinates.
Outside the allowed start region the event is empty already at time zero.
The number of forced or free coordinates can be zero.
-/

namespace RenewableSelfRevision.Coefficient
open Set MeasureTheory ProbabilityTheory RenewableSelfRevision.Wiener RenewableSelfRevision.LogConcave
open scoped NNReal

variable {ι E I F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : I ⊕ F → E →L[ℝ] ℝ) (Z : E →L[ℝ] ℝ)
    {G : Set (I ⊕ F → ℝ)} {S T : ℝ}

omit [NormedSpace ℝ E] in
theorem splice_first (w v : C(ℝ≥0,E)) {s : ℝ} (hs : s ≤ S) :
    splice S.toNNReal (w,v) s.toNNReal - splice S.toNNReal (w,v) 0 =
      w s.toNNReal - w 0 := by
  have he := Real.toNNReal_mono hs
  simp [splice, min_eq_left he, tsub_eq_zero_of_le he]

omit [NormedSpace ℝ E] in
theorem splice_last (w v : C(ℝ≥0,E)) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    splice S.toNNReal (w,v) (S+T).toNNReal - splice S.toNNReal (w,v) 0 =
      w S.toNNReal - w 0 + (v T.toNNReal - v 0) := by
  simp [splice, Real.toNNReal_add hS hT]
  abel


/-- At the join, one may reset free coordinates to zero in the upper bound.
The subsequent tuple tests form a subset of the full family. -/
theorem continuousEvent_splice (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (y : I → ℝ) (w v : C(ℝ≥0,E))
    (h : splice S.toNNReal (w,v) ∈ continuousEvent (uses R) G (S+T) y) :
    w ∈ continuousEvent (uses R) G S y ∧
    v ∈ continuousEvent (uses R) G T (fun i => y i + uses R w S (.inl i)) := by
  have hfull := (mixedPath_iff_tests (T := S+T) (uses_continuous R _)
    (uses_zero R _) hd hn y).mp h
  constructor
  · apply (mixedPath_iff_tests (uses_continuous R w) (uses_zero R w) hd hn y).mpr
    intro p hp
    have H := hfull p ⟨⟨hp.1.1, hp.1.2.trans (le_add_of_nonneg_right hT)⟩, hp.2⟩
    convert H using 2
    ext i
    cases i with
    | inl i => simp only [testVector, uses, splice_first w v hp.1.2]
    | inr j => simp only [testVector, uses, splice_first w v hp.1.2,
        splice_first w v ((hp.2 j).2.trans hp.1.2)]
  · apply (mixedPath_iff_tests (uses_continuous R v) (uses_zero R v) hd hn _).mpr
    intro p hp
    have H := hfull (S+p.1, fun j => S+p.2 j)
      ⟨⟨add_nonneg hS hp.1.1, add_le_add_left hp.1.2 _⟩,
        fun j => ⟨add_nonneg hS (hp.2 j).1, add_le_add_left (hp.2 j).2 _⟩⟩
    convert H using 2
    ext i
    cases i with
    | inl i => simp [testVector, uses, splice_last w v hS hp.1.1, add_assoc]
    | inr j => simp [testVector, uses, splice_last w v hS hp.1.1,
        splice_last w v hS (hp.2 j).1]



/-- Jointly closed in the artificial start and the half-line path. -/
theorem continuousEvent_closed (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (T : ℝ) :
    IsClosed {p : (I → ℝ) × C(ℝ≥0,E) | p.2 ∈ continuousEvent (uses R) G T p.1} := by
  let f (q : ℝ × (F → ℝ)) (p : (I → ℝ) × C(ℝ≥0,E)) :=
    mixedClip (testVector p.1 (uses R p.2) q)
  have he : {p : (I → ℝ) × C(ℝ≥0,E) | p.2 ∈ continuousEvent (uses R) G T p.1} =
      ⋂ q ∈ timeSet F T, f q ⁻¹' G := by
    ext p
    simp only [mem_setOf, mem_iInter, mem_preimage]
    exact mixedPath_iff_tests (uses_continuous R _) (uses_zero R _) hd hn _
  rw [he]
  refine isClosed_biInter fun q _ => hc.preimage (mixedClip_continuous.comp ?_)
  apply continuous_pi
  rintro (i | j) <;> simp only [testVector, uses] <;> fun_prop

noncomputable def sectionWeight (G : Set (I ⊕ F → ℝ)) (T : ℝ) (y : I → ℝ) :
    C(ℝ≥0,E) → ℝ :=
  (continuousEvent (uses R) G T y).indicator (fun w => Real.exp (mark Z T w))

theorem sectionWeight_nonneg (G : Set (I ⊕ F → ℝ)) (T : ℝ) (y : I → ℝ) (w : C(ℝ≥0,E)) :
    0 ≤ sectionWeight R Z G T y w :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) w

theorem sectionWeight_splice (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hS : 0 ≤ S) (hT : 0 ≤ T) (y : I → ℝ) (w v : C(ℝ≥0,E)) :
    sectionWeight R Z G (S+T) y (splice S.toNNReal (w,v)) ≤
      sectionWeight R Z G S y w *
      sectionWeight R Z G T (fun i => y i + uses R w S (.inl i)) v := by
  by_cases h : splice S.toNNReal (w,v) ∈ continuousEvent (uses R) G (S+T) y
  · obtain ⟨hw, hv⟩ := continuousEvent_splice R hd hn hS hT y w v h
    simp only [sectionWeight, indicator_of_mem h, indicator_of_mem hw, indicator_of_mem hv,
      mark, splice_last w v hS hT, map_add, Real.exp_add, le_rfl]
  · rw [sectionWeight, indicator_of_notMem h]
    exact mul_nonneg (sectionWeight_nonneg ..) (sectionWeight_nonneg ..)

variable [Fintype ι] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (L : (ι → ℝ) →L[ℝ] E)

theorem sectionWeight_integrable (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (T : ℝ) (y : I → ℝ) :
    Integrable (sectionWeight R Z G T y) (law L) :=
  (exp_mark_integrable Z L T).indicator
    ((continuousEvent_closed R hd hn hc T).preimage
      (continuous_const.prodMk continuous_id (f := fun _ => y))).measurableSet

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem sectionMass_nonneg (G : Set (I ⊕ F → ℝ)) (T : ℝ) (y : I → ℝ) :
    0 ≤ sectionMass R Z L G T y :=
  integral_nonneg (sectionWeight_nonneg R Z G T y)

theorem sectionMass_le [DecidableEq ι] (G : Set (I ⊕ F → ℝ)) (hT : 0 ≤ T) (y : I → ℝ) :
    sectionMass R Z L G T y ≤ Real.exp (T * (energy L Z : ℝ) / 2) := by
  calc
    _ ≤ ∫ w, Real.exp (mark Z T w) ∂law L := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall
        (sectionWeight_nonneg R Z G T y)) (exp_mark_integrable Z L T) ?_
      apply Filter.Eventually.of_forall
      intro w
      by_cases hw : w ∈ continuousEvent (uses R) G T y
      · exact le_of_eq (indicator_of_mem hw _)
      · exact (indicator_of_notMem hw _).le.trans (Real.exp_pos _).le
    _ = ∫ w, Real.exp (Z (w T.toNNReal)) ∂law L := by
      apply integral_congr_ae
      filter_upwards [starts_zero L] with w hw
      simp [mark, hw]
    _ = _ := by simpa [mgf, Real.coe_toNNReal T hT] using endpoint_mgf L Z T.toNNReal 1



noncomputable def sectionSup (G : Set (I ⊕ F → ℝ)) (T : ℝ) : ℝ :=
  ⨆ y, sectionMass R Z L G T y

theorem sectionMass_le_sup (G : Set (I ⊕ F → ℝ)) (hT : 0 ≤ T) (y : I → ℝ) :
    sectionMass R Z L G T y ≤ sectionSup R Z L G T := by
  classical
  refine le_ciSup ⟨Real.exp (T * (energy L Z : ℝ) / 2), ?_⟩ y
  rintro _ ⟨x, rfl⟩
  exact sectionMass_le R Z L G hT x

theorem sectionSup_nonneg (G : Set (I ⊕ F → ℝ)) (hT : 0 ≤ T) :
    0 ≤ sectionSup R Z L G T :=
  (sectionMass_nonneg R Z L G T 0).trans (sectionMass_le_sup R Z L G hT 0)

theorem sectionSup_le [DecidableEq ι] (G : Set (I ⊕ F → ℝ)) (hT : 0 ≤ T) :
    sectionSup R Z L G T ≤ Real.exp (T * (energy L Z : ℝ) / 2) :=
  ciSup_le (sectionMass_le R Z L G hT)

variable [CompleteSpace E]

theorem splice_integral (S : ℝ) {f : C(ℝ≥0,E) → ℝ} (hf : Integrable f (law L)) :
    (∫ w, f w ∂law L) =
      ∫ w, ∫ v, f (splice S.toNNReal (w,v)) ∂law L ∂law L := by
  have hp := splice_law L S.toNNReal
  have hi : Integrable f (((law L).prod (law L)).map (splice S.toNNReal)) :=
    hp.map_eq.symm ▸ hf
  have hj := hi.comp_measurable hp.measurable
  simpa only [hp.map_eq] using (integral_map hp.measurable.aemeasurable
    hi.aestronglyMeasurable).trans (integral_prod _ hj)

/-- Fubini, the one-sided join inequality, and the supremum at the subsequent start.
No measurable choice of an optimizing start is required. -/
theorem sectionMass_submul (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hS : 0 ≤ S) (hT : 0 ≤ T) (y : I → ℝ) :
    sectionMass R Z L G (S+T) y ≤ sectionMass R Z L G S y * sectionSup R Z L G T := by
  change (∫ w, sectionWeight R Z G (S+T) y w ∂law L) ≤
    (∫ w, sectionWeight R Z G S y w ∂law L) * _
  rw [splice_integral L S (sectionWeight_integrable R Z L hd hn hc _ _),
    ← integral_mul_const]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w =>
    integral_nonneg fun v => sectionWeight_nonneg ..)
      ((sectionWeight_integrable R Z L hd hn hc S y).mul_const _) ?_
  apply Filter.Eventually.of_forall
  intro w
  let x (i : I) := y i + uses R w S (.inl i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sectionMass_le_sup R Z L G hT x)
    (sectionWeight_nonneg R Z G S y w))
  unfold sectionMass
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => sectionWeight_nonneg ..)
    ((sectionWeight_integrable R Z L hd hn hc T x).const_mul _)
    (Filter.Eventually.of_forall (sectionWeight_splice R Z hd hn hS hT y w))

theorem sectionSup_submul (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    sectionSup R Z L G (S+T) ≤ sectionSup R Z L G S * sectionSup R Z L G T :=
  ciSup_le fun y => (sectionMass_submul R Z L hd hn hc hS hT y).trans
    (mul_le_mul_of_nonneg_right (sectionMass_le_sup R Z L G hS y)
      (sectionSup_nonneg R Z L G hT))


end RenewableSelfRevision.Coefficient

