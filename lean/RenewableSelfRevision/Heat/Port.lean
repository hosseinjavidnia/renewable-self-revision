import RenewableSelfRevision.Heat.Sandwich

/-! Portmanteau comparisons retain the direction of each deterministic
inclusion and do not assume any boundary has zero probability. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Markov Markov.Law RobinPass MeasureTheory Filter Topology
open scoped Classical
variable {τ p : ℝ} {a : ℕ → ℝ}
  {μ : ProbabilityMeasure C(Time τ,ℝ)} {ν : ℕ → ProbabilityMeasure C(Time τ,ℝ)}
  {G : Set C(Time τ,ℝ)}

theorem port_upper (hm : Tendsto ν atTop (𝓝 μ)) (hg : IsClosed G)
    (hp : Tendsto a atTop (𝓝 p))
    (h : ∀ᶠ n in atTop, a n ≤ (ν n : Measure _).real G) :
    p ≤ (μ : Measure _).real G := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (μ:Measure _) G)).mp
  rw [← (ENNReal.tendsto_ofReal hp).limsup_eq]
  have he : ∀ᶠ n in atTop, ENNReal.ofReal (a n) ≤ (ν n : Measure _) G :=
    h.mono fun n hn => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr hn
  exact (limsup_le_limsup he).trans (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hm hg)

theorem port_lower (hm : Tendsto ν atTop (𝓝 μ)) (hg : IsOpen G)
    (hp : Tendsto a atTop (𝓝 p))
    (h : ∀ᶠ n in atTop, (ν n : Measure _).real G ≤ a n) :
    (μ : Measure _).real G ≤ p := by
  have hn := h.mono fun _ he => measureReal_nonneg.trans he
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (μ:Measure _) G) (ge_of_tendsto hp hn)).mp
  rw [← (ENNReal.tendsto_ofReal hp).liminf_eq]
  have he : ∀ᶠ n in atTop, (ν n : Measure _) G ≤ ENNReal.ofReal (a n) :=
    h.mono fun n hn => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (measureReal_nonneg.trans hn)).mpr hn
  exact (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hm hg).trans (liminf_le_liminf he)

theorem prob_word (B : ℝ) (hg : MeasurableSet G) :
    (Q.sequenceLaw (T:=τ) Y () B : Measure C(Time τ,ℝ)).real G =
      Q.probability (horizon τ B) () (fun v => Q.scaledPath Y () τ B v ∈ G) := by
  have he : (Q.sequenceLaw (T:=τ) Y () B : Measure C(Time τ,ℝ)).real G =
      ∫ _ in G, (1:ℝ) ∂(Q.sequenceLaw (T:=τ) Y () B : Measure C(Time τ,ℝ)) := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [he,← integral_indicator hg,sequenceLaw,distribution_integral]
  refine Q.expect_congr fun v _ _ => ?_
  simp only [Set.indicator]

variable {σ w x b : ℝ}

theorem upper_compare (hs : 0 < σ) (ht : 0 < τ) (hx : 0 ≤ x)
    (hw : 0 < w) (hx' : x ≤ w) :
    (Wiener.window L τ).real (loose (σ • X) τ x w) ≤ target σ τ x w := by
  have he := (Q.row_invariance () () Y centered ht.le).comp (clock_top hs hw)
  refine port_lower he (loose_open _ _ _ _) (grid_limit hs hw ht hx hx') ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Function.comp_apply,prob_word _ (loose_open _ _ _ _).measurableSet]
  exact Q.probability_mono fun _ hv h => cap_safe hs hw hN ht.le hx hv (loose_sub _ _ _ _ h)

theorem lower_compare (hs : 0 < σ) (ht : 0 < τ) (hx : 0 ≤ x)
    (hw : 0 < w) (hx' : x ≤ w) (hb : w < b) :
    target σ τ x w ≤ (Wiener.window L τ).real (cap (σ • X) τ x b) := by
  have he := (Q.row_invariance () () Y centered ht.le).comp (clock_top hs hw)
  refine port_upper he (cap_closed _ _ _ _) (grid_limit hs hw ht hx hx') ?_
  have hd := ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop w).const_mul 2
  have hmargin := (hd.const_add w).eventually_lt_const (show w+2*0 < b by simpa)
  filter_upwards [eventually_gt_atTop 0,hmargin] with N hN hm
  rw [Function.comp_apply,prob_word _ (cap_closed _ _ _ _).measurableSet]
  exact Q.probability_mono fun _ hv h t => (safe_cap hs hw hN hx hv h t).trans hm.le

end RenewableSelfRevision.Heat
