import RenewableSelfRevision.Nonlinear.Iteration

/-! A probability comparison from eventual pointwise inclusions. This
avoids interchanging limits at a potentially charged boundary. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter Topology
open scoped NNReal Classical
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
  {f g : ℕ → Set Ω} {U V : Set Ω} {q C : ℝ}

theorem mass_union (hf : Monotone f) :
    Tendsto (fun n => μ.real (f n)) atTop (𝓝 (μ.real (⋃ n, f n))) :=
  ENNReal.tendsto_toReal (measure_ne_top μ _) |>.comp (tendsto_measure_iUnion_atTop hf)

theorem mass_inter (hf : Antitone f) (hm : ∀ i, MeasurableSet (f i)) :
    Tendsto (fun n => μ.real (f n)) atTop (𝓝 (μ.real (⋂ n, f n))) :=
  ENNReal.tendsto_toReal (measure_ne_top μ _) |>.comp
    (tendsto_measure_iInter_atTop (fun i => (hm i).nullMeasurableSet) hf ⟨0,measure_ne_top _ _⟩)

theorem event_compare (hq : 0 < q) (hC : 0 ≤ C)
    (hg : ∀ n, MeasurableSet (g n))
    (hf : ∀ᶠ n in atTop, μ.real (f n) ≤ C*(μ.real (g n))^q)
    (hu : ∀ w ∈ U, ∀ᶠ n in atTop, w ∈ f n)
    (hv : ∀ w ∉ V, ∀ᶠ n in atTop, w ∉ g n) :
    μ.real U ≤ C*(μ.real V)^q := by
  let a (n : ℕ) := ⋂ m ≥ n, f m
  let b (n : ℕ) := ⋃ m ≥ n, g m
  have ha : Monotone a := fun _ _ h _ hw =>
    mem_iInter₂.mpr fun m hm => mem_iInter₂.mp hw m (h.trans hm)
  have hb : Antitone b := by
    intro i j h w hw
    obtain ⟨m,hm,hw'⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨m,h.trans hm,hw'⟩
  have hmb (n : ℕ) : MeasurableSet (b n) :=
    MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => hg m
  have h1 : U ⊆ ⋃ n, a n := by
    intro w hw
    obtain ⟨n,hn⟩ := eventually_atTop.mp (hu w hw)
    exact mem_iUnion.mpr ⟨n,mem_iInter₂.mpr hn⟩
  have h2 : (⋂ n, b n) ⊆ V := by
    intro w hw
    by_contra hn
    obtain ⟨n,h'⟩ := eventually_atTop.mp (hv w hn)
    obtain ⟨m,hm,h''⟩ := mem_iUnion₂.mp (show w ∈ ⋃ m ≥ n, g m from mem_iInter.mp hw n)
    exact h' m hm h''
  refine (measureReal_mono h1).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow measureReal_nonneg (measureReal_mono h2) hq.le) hC))
  refine le_of_tendsto_of_tendsto (mass_union μ ha)
    (((mass_inter μ hb hmb).rpow_const (Or.inr hq.le)).const_mul C) ?_
  filter_upwards [hf] with n hn
  have hl : a n ⊆ f n := fun _ hw => mem_iInter₂.mp hw n le_rfl
  have hr : g n ⊆ b n := fun _ hw => mem_iUnion₂.mpr ⟨n,le_rfl,hw⟩
  exact (measureReal_mono hl).trans (hn.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow measureReal_nonneg (measureReal_mono hr) hq.le) hC))

end RenewableSelfRevision.Nonlinear
