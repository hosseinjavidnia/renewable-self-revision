import RenewableSelfRevision.HistoricalTransitionAudit.Tail

noncomputable section
namespace RenewableSelfRevision.HistoricalTransitionAudit.Shifts
open Real MeasureTheory ProbabilityTheory Finset Filter HistoricalDynamics.Shared
open scoped Topology

variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSingletonClass T]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (z : ℕ → Ω → T)
  (me : ∀ i, Measurable (z i)) (hi : iIndepFun z μ) (hd : ∀ i, IdentDistrib (z i) (z 0) μ μ)

include me hi hd in
theorem visits (x : T) (h : 0<μ.real {ω | z 0 ω=x}) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, ∃ i≥n,z i ω=x := by
  let f := ({x} : Set T).indicator (1 : T → ℝ)
  let Y := fun n => f ∘ z n
  have hm : Measurable f := measurable_one.indicator (measurableSet_singleton x)
  have he : Y 0 = ({ω | z 0 ω=x} : Set Ω).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases he : z 0 ω=x <;> simp [f,Y,Set.indicator,he]
  have hs : MeasurableSet {ω | z 0 ω=x} := (me 0) (measurableSet_singleton x)
  have hf : Integrable (Y 0) μ := by
    rw [he]
    exact (integrable_const (1:ℝ)).indicator hs
  have hp : 0<∫ ω, Y 0 ω ∂μ := by rw [he,integral_indicator_one hs]; exact h
  filter_upwards [strong_law_ae_real Y hf (fun _ _ h' => (hi.indepFun h').comp hm hm)
    (fun i => (hd i).comp hm)] with ω hw
  intro n
  by_contra! h'
  have hu : Tendsto (fun k : ℕ => (∑ i ∈ range n, Y i ω) / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply hp.ne
  apply tendsto_nhds_unique_of_eventuallyEq hu hw
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sum_range_add]
  have hh (i : ℕ) : Y (n+i) ω=0 := by simp [Y,f,Set.indicator,h' _ (by omega : n≤n+i)]
  simp [hh]

include me hi hd in
theorem changes {x y : T} (hx : 0<μ.real {ω | z 0 ω=x}) (hy : 0<μ.real {ω | z 0 ω=y})
    (hxy : x≠y) : ∀ᵐ ω ∂μ, ∀ n : ℕ, ∃ i≥n,z (i+1) ω≠z i ω := by
  filter_upwards [visits z me hi hd x hx,visits z me hi hd y hy] with ω ax ay
  intro n
  by_contra! h
  have he (i : ℕ) (hin : n ≤ i) : z i ω=z n ω := by
    induction i,hin using Nat.le_induction with
    | base => rfl
    | succ i h' ih => exact (h i h').trans ih
  obtain ⟨i,hi',h₁⟩ := ax n
  obtain ⟨j,hj,h₂⟩ := ay n
  exact hxy (h₁.symm.trans ((he _ hi').trans ((he _ hj).symm.trans h₂)))

end RenewableSelfRevision.HistoricalTransitionAudit.Shifts
