import RenewableSelfRevision.Coefficient.Pressure
import RenewableSelfRevision.Coefficient.SmallBall
import RenewableSelfRevision.Coefficient.Fekete

/-!
# Real-time pressure of reflected weighted survival

The coefficient pressure is the infimum of normalized log masses over all strictly
positive horizons. Positivity on inner sections follows from exponential confinement.
-/

namespace RenewableSelfRevision.Coefficient
open Filter Set MeasureTheory RenewableSelfRevision.Wiener RenewableSelfRevision.LogConcave
open scoped NNReal Topology

variable {ι E I F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : I ⊕ F → E →L[ℝ] ℝ) (Z : E →L[ℝ] ℝ)
    {G : Set (I ⊕ F → ℝ)} {T ε γ : ℝ} {y : I → ℝ}

def safeStart (G : Set (I ⊕ F → ℝ)) (ε : ℝ) (y : I → ℝ) : Prop :=
  (∀ i, ε ≤ y i) ∧ Sum.elim (fun i => y i + ε) (fun _ => 2 * ε) ∈ G

theorem box_safe (hg : (fun _ => γ) ∈ G) :
    safeStart G (γ/2) (fun _ => γ/2) := by
  refine ⟨fun _ => le_rfl, ?_⟩
  convert hg using 1
  ext i
  cases i <;> simp
  ring

theorem safeStart_event (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hy : safeStart G ε y) (w : C(ℝ≥0,E))
    (hw : ∀ t ∈ Icc (0:ℝ) T, ∀ i, |uses R w t i| ≤ ε) :
    w ∈ continuousEvent (uses R) G T y := by
  apply (mixedPath_iff_tests (uses_continuous R w) (uses_zero R w) hd hn y).mpr
  intro p hp
  apply hd _ hy.2
  · rintro (i | j)
    · change 0 ≤ y i + uses R w p.1 (.inl i)
      linarith [(abs_le.mp (hw p.1 hp.1 (.inl i))).1, hy.1 i]
    · exact le_max_left _ _
  · rintro (i | j)
    · exact add_le_add_left (abs_le.mp (hw p.1 hp.1 (.inl i))).2 _
    · refine max_le (hn _ hy.2 (.inr j)) ?_
      change uses R w p.1 (.inr j) - uses R w (p.2 j) (.inr j) ≤ 2*ε
      have hh := hw (p.2 j) ⟨(hp.2 j).1, (hp.2 j).2.trans hp.1.2⟩ (.inr j)
      linarith [(abs_le.mp hh).1, (abs_le.mp (hw p.1 hp.1 (.inr j))).2]

variable [Fintype I] [Fintype F]

theorem uniform_radius (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : E, ‖x‖ ≤ δ → ∀ i, |R i x| ≤ ε := by
  let C := (∑ i, ‖R i‖) + 1
  have hc : 0 < C := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    one_pos
  refine ⟨ε / C, div_pos he hc, fun x hx i => ?_⟩
  have hi : ‖R i‖ ≤ C := le_trans
    (Finset.single_le_sum (f := fun i => ‖R i‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)) (le_add_of_nonneg_right zero_le_one)
  rw [← Real.norm_eq_abs]
  exact ((R i).le_opNorm x).trans ((mul_le_mul hi hx (norm_nonneg _) hc.le).trans_eq
    (mul_div_cancel₀ _ hc.ne'))

variable [Fintype ι] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [CompleteSpace E] (L : (ι → ℝ) →L[ℝ] E)

omit [Fintype I] [Fintype F] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem centered_ball_measurable (T δ : ℝ) :
    MeasurableSet {w : C(ℝ≥0,E) | ∀ t ∈ Icc (0:ℝ) T, ‖w t.toNNReal - w 0‖ ≤ δ} := by
  simp only [setOf_forall]
  exact (isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le ((continuous_eval_const _).sub (continuous_eval_const _)).norm
      continuous_const).measurableSet

theorem sectionMass_exponential (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (he : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ T : ℝ, 0 ≤ T → ∀ y, safeStart G ε y →
      Real.exp (-A*(T+1)) ≤ sectionMass R Z L G T y := by
  obtain ⟨δ,hδ,hr⟩ := uniform_radius R he
  obtain ⟨A,hA,hp⟩ := wiener_small_ball L hδ
  let d := ‖Z‖ * δ
  have hd₀ : 0 ≤ d := mul_nonneg (norm_nonneg _) hδ.le
  refine ⟨A+d, add_nonneg hA hd₀, fun T hT y hy => ?_⟩
  let B : Set C(ℝ≥0,E) := {w | ∀ t ∈ Icc (0:ℝ) T, ‖w t.toNNReal - w 0‖ ≤ δ}
  have hB : MeasurableSet B := centered_ball_measurable T δ
  calc
    _ ≤ Real.exp (-A*(T+1) + -d) :=
      Real.exp_le_exp.mpr (by nlinarith)
    _ ≤ (law L).real B * Real.exp (-d) := by
      rw [Real.exp_add]
      exact mul_le_mul_of_nonneg_right (hp T hT) (Real.exp_pos _).le
    _ = ∫ w, B.indicator (fun _ => Real.exp (-d)) w ∂law L := by
      rw [integral_indicator_const _ hB, smul_eq_mul]
    _ ≤ _ := by
      refine integral_mono ((integrable_const _).indicator hB)
        (sectionWeight_integrable R Z L hd hn hc T y) (fun w => ?_)
      by_cases hw : w ∈ B
      · have huse := safeStart_event R hd hn hy w (fun t ht => hr _ (hw t ht))
        rw [indicator_of_mem hw, indicator_of_mem huse, Real.exp_le_exp]
        have hh : |mark Z T w| ≤ d := (Z.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hw T (right_mem_Icc.mpr hT)) (norm_nonneg _))
        exact (abs_le.mp hh).1
      · rw [indicator_of_notMem hw]
        exact sectionWeight_nonneg ..


theorem sectionMass_pos (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (he : 0 < ε) (hT : 0 ≤ T) (hy : safeStart G ε y) :
    0 < sectionMass R Z L G T y := by
  obtain ⟨_,_,h⟩ := sectionMass_exponential R Z L hd hn hc he
  exact (Real.exp_pos _).trans_le (h T hT y hy)

theorem sectionSup_pos (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) (hT : 0 ≤ T) :
    0 < sectionSup R Z L G T :=
  (sectionMass_pos R Z L hd hn hc (half_pos hγ) hT (box_safe hg)).trans_le
    (sectionMass_le_sup R Z L G hT _)

noncomputable def pressure (G : Set (I ⊕ F → ℝ)) : ℝ :=
  ⨅ t : Ioi (0 : ℝ), Real.log (sectionSup R Z L G t.val) / t.val

theorem sectionSup_log_estimates (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    let f := fun T => Real.log (sectionSup R Z L G T)
    ∃ C A : ℝ, (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → f (s+t) ≤ f s + f t) ∧
      (∀ s, 0 ≤ s → f s ≤ C*s) ∧ (∀ s, 1 ≤ s → -A*s ≤ f s) := by
  classical
  have hp := fun {t : ℝ} (ht : 0 ≤ t) => sectionSup_pos R Z L hd hn hc hγ hg ht
  obtain ⟨A,hA,h⟩ := sectionMass_exponential R Z L hd hn hc (half_pos hγ)
  refine ⟨(energy L Z : ℝ) / 2, 2 * A, fun s t hs ht => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [← Real.log_mul (hp hs).ne' (hp ht).ne']
    exact Real.log_le_log (hp (add_nonneg hs ht)) (sectionSup_submul R Z L hd hn hc hs ht)
  · have H := Real.log_le_log (hp hs) (sectionSup_le R Z L G hs)
    rw [Real.log_exp] at H
    exact H.trans_eq (by ring)
  · have hs₀ := zero_le_one.trans hs
    have H := (h s hs₀ _ (box_safe hg)).trans (sectionMass_le_sup R Z L G hs₀ _)
    have H' := Real.log_le_log (Real.exp_pos _) H
    rw [Real.log_exp] at H'
    exact le_trans (by nlinarith) H'

theorem pressure_le (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) (hT : 0 < T) :
    pressure R Z L G ≤ Real.log (sectionSup R Z L G T) / T := by
  obtain ⟨_,A,hm,hu,hl⟩ := sectionSup_log_estimates R Z L hd hn hc hγ hg
  let f (s : Ioi (0 : ℝ)) := Real.log (sectionSup R Z L G s.val) / s.val
  have hb : BddBelow (range f) := by
    refine ⟨-A, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact subadd_lower hm hu hl s.property
  exact ciInf_le hb ⟨T,hT⟩

/-- The submultiplicative pressure exists as a finite real number at every price,
even when some observations or driving directions are linearly dependent. -/
theorem pressure_tendsto (hd : Downward G) (hn : ∀ g ∈ G, 0 ≤ g)
    (hc : IsClosed G) (hγ : 0 < γ) (hg : (fun _ => γ) ∈ G) :
    Tendsto (fun t => Real.log (sectionSup R Z L G t) / t) atTop
      (𝓝 (pressure R Z L G)) := by
  obtain ⟨_,_,hm,hu,hl⟩ := sectionSup_log_estimates R Z L hd hn hc hγ hg
  exact subadd_tendsto hm hu hl


end RenewableSelfRevision.Coefficient

