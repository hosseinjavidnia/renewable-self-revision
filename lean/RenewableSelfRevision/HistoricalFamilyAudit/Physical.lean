import RenewableSelfRevision.HistoricalFamilyAudit.Clock
import RenewableSelfRevision.Family.Ancestry

noncomputable section
namespace RenewableSelfRevision.HistoricalFamilyAudit
open ProbabilityTheory MeasureTheory Filter Set Finset Topology
open scoped ENNReal

namespace Clock
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {M L : ℝ}

/-- The process is allowed to stop. Only an infinite event path requires
a positive rate at every index. Single events add at most one compartment. -/
structure InfiniteRun (M L : ℝ) (x time population rate : ℕ → ℝ) : Prop where
  start : population 0 ≤ M
  growth : ∀ i,population (i+1) ≤ population i + 1
  bound : ∀ i, rate i ≤ L * population i
  positive : ∀ i, 0 < rate i
  origin : time 0 = 0
  advance : ∀ i, time (i+1) = time i + x i/rate i

theorem path {x time population rate : ℕ → ℝ} (hm : 0 < M) (hl : 0 < L)
    (run : InfiniteRun M L x time population rate) (hx : ∀ i,0 ≤ x i)
    (n : ℕ) : (∑ j ∈ range n, x j/(M+j)) ≤ L*time n := by
  have hp (i : ℕ) : population i ≤ M + i := by
    induction i with
    | zero => simpa using run.start
    | succ i ih => rw [Nat.cast_succ,←add_assoc]; exact (run.growth i).trans (by gcongr)
  induction n with
  | zero => simp [run.origin]
  | succ n ih =>
    rw [sum_range_succ,run.advance,mul_add]
    refine add_le_add ih ?_
    have hr := run.positive n
    have hu := (run.bound n).trans (mul_le_mul_of_nonneg_left (hp n) hl.le)
    rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) hr]
    exact (mul_le_mul_of_nonneg_left hu (hx n)).trans_eq (by ring)

theorem no_accumulation (hm : 0 < M) (hl : 0 < L)
    (hX : iIndepFun X μ) (hc : ∀ i, Measurable (X i))
    (hlaw : ∀ i, μ.map (X i) = expMeasure 1)
    (hx : ∀ i, ∀ᵐ w ∂μ, 0 ≤ X i w) :
    ∀ᵐ w ∂μ, ∀ time population rate : ℕ → ℝ,
      InfiniteRun M L (fun i => X i w) time population rate →
        ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (time ∘ φ) atTop atTop := by
  filter_upwards [unbounded hm hX hc hlaw,ae_all_iff.mpr hx] with w hw hn t p r h φ hφ
  have hmono : Monotone t := monotone_nat_of_le_succ (fun i => by
    rw [h.advance]
    exact le_add_of_nonneg_right (div_nonneg (hn i) (h.positive i).le))
  apply Tendsto.comp _ hφ.tendsto_atTop
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨i,hi⟩ := hw (L*b)
  have he := hi.trans_le (path hm hl h hn i)
  filter_upwards [eventually_ge_atTop i] with k hk
  exact ((mul_lt_mul_iff_right₀ hl).mp he).le.trans (hmono hk)

omit [IsProbabilityMeasure μ] in
theorem support (X : Ω → ℝ) (hm : Measurable X) (hl : μ.map X = expMeasure 1) :
    ∀ᵐ w ∂μ, 0 ≤ X w := by
  rw [ae_iff]
  have he : {w | ¬0 ≤ X w} = X ⁻¹' Set.Iio 0 := by ext w; simp
  rw [he,←Measure.map_apply hm measurableSet_Iio,hl]
  change volume.withDensity (exponentialPDF 1) (Set.Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

end Clock

namespace Funding
variable {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Monotone export at least ε per completion bounds even an adaptively
chosen subsequence of completion times. -/
theorem finite {B ε : ℝ} (hε : 0 < ε) (waste : ℕ → ℝ)
    (start : 0 ≤ waste 0) (bound : ∀ n,waste n ≤ B)
    (h : ∀ n, waste n + ε ≤ waste (n+1)) : False := by
  obtain ⟨n,hn⟩ := exists_nat_gt (B/ε)
  rw [div_lt_iff₀ hε] at hn
  have hg (j : ℕ) : j*ε ≤ waste j := by
    induction j with
    | zero => simpa using start
    | succ j ih => rw [Nat.cast_succ,add_mul,one_mul]; exact (add_le_add_right ih _).trans (h j)
  exact (not_lt.mpr ((hg n).trans (bound n))) hn

theorem ultimately_empty [Fintype A] (T : A → Ω → ℝ) (live : A → ℝ → Ω → Prop)
    (h : ∀ i,∀ᵐ w ∂μ,∀ t,T i w ≤ t → ¬live i t w) :
    ∀ᵐ w ∂μ,∃ B : ℝ,∀ t,B ≤ t → ∀ i,¬live i t w := by
  filter_upwards [ae_all_iff.mpr h] with w hw
  refine ⟨∑ i, max (T i w) 0, fun t ht i => hw i t ?_⟩
  exact (le_max_left (T i w) 0).trans ((single_le_sum (f:=fun i => max (T i w) 0)
    (fun _ _ => le_max_right _ _) (mem_univ i)).trans ht)

end Funding
end RenewableSelfRevision.HistoricalFamilyAudit
