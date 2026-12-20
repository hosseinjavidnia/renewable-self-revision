import RenewableSelfRevision.Probe.Port
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set Markov Markov.Law Reserve
open scoped Classical
variable {ι S A E : Type*} [Fintype A] [Fintype S] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T B K b : ℝ} {w : List A} {x : ι → ℝ} {i : S}
  {F : Set C(Wiener.Time T,E)}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem sandwich (he : ∀ j i a, net (L j) i a = ℓ j (Y i a))
    (hT : 0 < T) (x : ι → ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ B in atTop, ∀ i y, y ∈ box ι → ‖y-x‖ < δ →
      sample Q (Q.correct o Y) T B i (interiorTest ℓ T x (1-2*δ)) ≤ trial Q L T B y i ∧
      trial Q L T B y i ≤ sample Q (Q.correct o Y) T B i (shut ℓ T x (1+2*δ)) := by
  obtain ⟨K,hk⟩ := Q.finite_channels o Y L ℓ
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_id.const_div_atTop (5*K)).eventually_lt_const hd,
    (tendsto_id.const_div_atTop (2*(K*K+2*K))).eventually_lt_const hd] with B hB h1 h2 i y hy hxy
  have hh (j : ι) : -δ ≤ y j - x j ∧ y j - x j ≤ δ := abs_le.mp (by
    rw [← Real.norm_eq_abs]
    exact (pi_norm_le_iff_of_nonneg hd.le).mp hxy.le j)
  constructor
  · apply Q.probability_mono
    intro w hw h
    have hl := relax ℓ hd.le (fun j => (show y j ≤ x j+δ by linarith [hh j]))
      (inside ℓ T x _ h)
    exact lower_path_all Q o Y L ℓ hB hy.1 hT hk he
      (by have := (div_lt_iff₀ hB).mp h1; linarith) hw hl
  apply Q.probability_mono
  intro w _ h
  have hu := relax ℓ hd.le (fun j => (show x j ≤ y j+δ by linarith [hh j]))
    (upper_path_all Q o Y L ℓ hB hy.1 hk he h T)
  rw [test_iff] at hu ⊢
  exact fun t j => (hu t j).trans (by simp only [id_eq] at h2; linarith)

theorem local_limit (he : ∀ j i a, net (L j) i a = ℓ j (Y i a))
    (hT : 0 < T) (hy : Q.center o (Q.row Y) = 0)
    (hv : fluctuates ℓ (Q.driver o (Q.correct o Y))) (hx : x ∈ box ι)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ B in atTop, ∀ i y, y ∈ box ι → ‖y-x‖ < δ →
      |trial Q L T B y i - response ℓ (Q.driver o (Q.correct o Y)) T x| < ε := by
  let D := Q.driver o (Q.correct o Y)
  let r := response ℓ D T x
  have hl := mass_cont ℓ D hv hT hx (interiorTest ℓ T)
    (fun _ _ => (opened ..).measurableSet) (fun _ _ => Subset.refl _) (inside ℓ T)
  have hu := mass_cont ℓ D hv hT hx (shut ℓ T)
    (fun _ _ => (closed ..).measurableSet) (inside ℓ T) (fun _ _ => Subset.refl _)
  have hn : Tendsto (fun d : ℝ => (x,1-2*d)) (𝓝[>] 0) (𝓝 (x,1)) := by
    simpa using tendsto_const_nhds (x:=x) |>.prodMk_nhds
      (show Tendsto (fun d : ℝ => 1-2*d) (𝓝[>] 0) (𝓝 (1-2*0)) from
        (show Continuous (fun d : ℝ => 1-2*d) by fun_prop).continuousWithinAt)
  have hp : Tendsto (fun d : ℝ => (x,1+2*d)) (𝓝[>] 0) (𝓝 (x,1)) := by
    simpa using tendsto_const_nhds (x:=x) |>.prodMk_nhds
      (show Tendsto (fun d : ℝ => 1+2*d) (𝓝[>] 0) (𝓝 (1+2*0)) from
        (show Continuous (fun d : ℝ => 1+2*d) by fun_prop).continuousWithinAt)
  obtain ⟨δ,hδ,hl',hu'⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
    (((hl.comp hn).eventually_const_lt (show r-ε < r by linarith)).and
      ((hu.comp hp).eventually_lt_const (show r < r+ε by linarith)))).exists
  refine ⟨δ,hδ,?_⟩
  filter_upwards [sandwich Q o Y L ℓ he hT x hδ,
    sample_lower Q o Y hy hT (opened ℓ T x (1-2*δ)) hl',
    sample_upper Q o Y hy hT (closed ℓ T x (1+2*δ)) hu'] with B hs hlB huB i y hbox hclose
  obtain ⟨ha,hb⟩ := hs i y hbox hclose
  change |trial Q L T B y i - r| < ε
  rw [abs_lt]
  constructor <;> linarith only [ha,hb,hlB i,huB i]

end RenewableSelfRevision.Probe
