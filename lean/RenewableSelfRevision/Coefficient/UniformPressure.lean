import RenewableSelfRevision.Coefficient.PressureLimit

/-!
# A uniform finite lower bound on pressure over all prices

The covariance may vanish. Reflection of the entire driving path changes
the sign of every linear price and preserves centered confinement.
-/

namespace RenewableSelfRevision.Coefficient
open Filter Set ProbabilityTheory MeasureTheory RenewableSelfRevision.Wiener RenewableSelfRevision.LogConcave
open scoped NNReal Topology

variable {ι E I F : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
    (R : I ⊕ F → E →L[ℝ] ℝ) (Z : E →L[ℝ] ℝ) (L : (ι → ℝ) →L[ℝ] E)
    {G : Set (I ⊕ F → ℝ)} {T γ : ℝ}

theorem wiener_neg : MeasurePreserving (fun w : C(ℝ≥0,E) => -w) (law L) (law L) := by
  let neg (w : C(ℝ≥0,E)) := -w
  have hm : Measurable neg :=
    (ContinuousMap.measurable_iff_eval _).mpr fun _ => (eval_measurable _).neg
  have he : mix (E := E) (-1) 0 = neg ∘ Prod.fst := by
    funext p
    ext t
    simp [mix,neg,amplify]
  have h := (mix_law L (r := -1) (s := 0) (by norm_num)).map_eq
  rw [he, ← Measure.map_map hm measurable_fst, measurePreserving_fst.map_eq] at h
  exact ⟨hm,h⟩

theorem symmetric_event_le {A : Set C(ℝ≥0,E)} (hm : MeasurableSet A)
    (hs : ∀ w, -w ∈ A ↔ w ∈ A) (T : ℝ) :
    (law L).real A ≤ ∫ w, A.indicator (fun v => Real.exp (mark Z T v)) w ∂law L := by
  let f := A.indicator (fun v => Real.exp (mark Z T v))
  have hi : Integrable f (law L) := (exp_mark_integrable Z L T).indicator hm
  have hn := wiener_neg L
  have hi' : Integrable f ((law L).map (fun w : C(ℝ≥0,E) => -w)) :=
    hn.map_eq.symm ▸ hi
  have hj : Integrable (fun w => f (-w)) (law L) := hi'.comp_measurable hn.measurable
  have he : (∫ w, f (-w) ∂law L) = ∫ w, f w ∂law L := by
    simpa only [hn.map_eq] using (integral_map hn.measurable.aemeasurable
      hi'.aestronglyMeasurable).symm
  have hp (w : C(ℝ≥0,E)) : A.indicator (fun _ => (2:ℝ)) w ≤ f w + f (-w) := by
    by_cases hw : w ∈ A
    · have h₀ : mark Z T (-w) = -mark Z T w := by
        simp only [mark, ContinuousMap.neg_apply, neg_sub_neg, map_sub, neg_sub]
      simp only [f, indicator_of_mem hw, indicator_of_mem ((hs w).mpr hw), h₀]
      linarith [Real.add_one_le_exp (mark Z T w), Real.add_one_le_exp (-mark Z T w)]
    · simp [f, hw, mt (hs w).mp hw]
  have h := integral_mono ((integrable_const _).indicator hm) (hi.add hj) hp
  simp only [integral_indicator_const _ hm, smul_eq_mul, Pi.add_apply, integral_add hi hj, he] at h
  change _ ≤ ∫ w, f w ∂law L
  linarith

variable [Fintype I] [Fintype F]

theorem sectionSup_uniform_exponential (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 0 ≤ T → ∀ Z : E →L[ℝ] ℝ,
      Real.exp (-A*(T+1)) ≤ sectionSup R Z L G T := by
  obtain ⟨δ,hδ,hr⟩ := uniform_radius R (half_pos hγ)
  obtain ⟨A,hA,hp⟩ := wiener_small_ball L hδ
  refine ⟨A,hA,fun T hT Z => ?_⟩
  let B : Set C(ℝ≥0,E) := {w | ∀ t ∈ Icc (0:ℝ) T, ‖w t.toNNReal - w 0‖ ≤ δ}
  have hs (w : C(ℝ≥0,E)) : -w ∈ B ↔ w ∈ B := by
    simp only [B, mem_setOf, ContinuousMap.neg_apply, neg_sub_neg]
    exact forall_congr' fun t => forall_congr' fun _ => by rw [norm_sub_rev]
  have he : B ⊆ continuousEvent (uses R) G T (fun _ => γ/2) :=
    fun w hw => safeStart_event R hd hn (box_safe hg) w (fun t ht => hr _ (hw t ht))
  have hm : MeasurableSet B := centered_ball_measurable T δ
  have hm' : MeasurableSet (continuousEvent (uses R) G T (fun _ => γ/2)) :=
    ((continuousEvent_closed R hd hn hc T).preimage
      (continuous_const.prodMk continuous_id (f := fun _ => fun _ => γ/2))).measurableSet
  exact (hp T hT).trans ((symmetric_event_le Z L hm hs T).trans
    ((weighted_event_mono he hm hm' (exp_mark_integrable Z L T)
      (fun _ => (Real.exp_pos _).le)).trans (sectionMass_le_sup R Z L G hT _)))



theorem pressure_uniform (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    ∃ B : ℝ, ∀ Z : E →L[ℝ] ℝ, B ≤ pressure R Z L G := by
  obtain ⟨A,hA,hp⟩ := sectionSup_uniform_exponential R L hd hn hc hγ hg
  refine ⟨-(2*A), fun Z => ge_of_tendsto (pressure_tendsto R Z L hd hn hc hγ hg) ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  have ht' := zero_lt_one.trans_le ht
  have h := Real.log_le_log (Real.exp_pos _) (hp T ht'.le Z)
  rw [Real.log_exp] at h
  exact (le_div_iff₀ ht').mpr (le_trans (by nlinarith) h)

theorem pressure_bddBelow {V : Type*} (P : V → E →L[ℝ] ℝ)
    (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    BddBelow (range fun v => pressure R (P v) L G) := by
  obtain ⟨B,h⟩ := pressure_uniform R L hd hn hc hγ hg
  refine ⟨B, ?_⟩
  rintro _ ⟨v,rfl⟩
  exact h _


end RenewableSelfRevision.Coefficient
