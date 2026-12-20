import RenewableSelfRevision.Replacement.First
noncomputable section
namespace RenewableSelfRevision.Family
open MeasureTheory Filter Topology Set
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {N : Ω → ℕ} {x y : ℝ}

def roll (x : ℝ) (n : ℕ) := ∑ k ∈ Finset.range n, (1-x)^k

theorem scale (x : ℝ) (n : ℕ) : x * roll x n = 1-(1-x)^n := by
  simpa [roll] using mul_neg_geom_sum (1-x) n

theorem bounded (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    0 ≤ roll x n ∧ roll x n ≤ n := by
  have hh := sub_nonneg.mpr hx.2
  constructor
  · exact Finset.sum_nonneg fun _ _ => by positivity
  calc
    _ ≤ ∑ _k ∈ Finset.range n,(1:ℝ) := Finset.sum_le_sum fun _ _ =>
      pow_le_one₀ hh (sub_le_self _ hx.1)
    _ = _ := by simp

theorem strict (hx : x ∈ Ioc (0:ℝ) 1) {n : ℕ} (hn : 2 ≤ n) : roll x n < n := by
  have hh : 0 ≤ 1-x := sub_nonneg.mpr hx.2
  calc
    _ < ∑ _k ∈ Finset.range n,(1:ℝ) := by
      apply Finset.sum_lt_sum (fun _ _ => pow_le_one₀ hh (sub_le_self _ hx.1.le))
      exact ⟨1,Finset.mem_range.mpr hn,by rw [pow_one];linarith [hx.1]⟩
    _ = _ := by simp

def ratio (μ : Measure Ω) (N : Ω → ℕ) (x : ℝ) := ∫ z, roll x (N z) ∂μ
def next (μ : Measure Ω) (N : Ω → ℕ) (x : ℝ) := ∫ z, 1-(1-x)^(N z) ∂μ
def mean (μ : Measure Ω) (N : Ω → ℕ) := ∫ z, (N z:ℝ) ∂μ

theorem next_eq (μ : Measure Ω) (N : Ω → ℕ) (x : ℝ) :
    next μ N x = x*ratio μ N x := by
  unfold next ratio
  rw [←integral_const_mul]
  simp_rw [scale]

theorem origin (μ : Measure Ω) (N : Ω → ℕ) : ratio μ N 0 = mean μ N := by
  simp [ratio,mean,roll]

theorem observed (hN : Measurable N) (x : ℝ) :
    AEStronglyMeasurable (fun z => roll x (N z)) μ :=
  ((measurable_of_countable (roll x)).comp hN).aestronglyMeasurable

theorem ri (hN : Measurable N) (hi : Integrable (fun z => (N z:ℝ)) μ)
    (hx : x ∈ Icc (0:ℝ) 1) : Integrable (fun z => roll x (N z)) μ :=
  hi.mono' (observed hN x) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (bounded hx _).1]
    exact (bounded hx _).2)

theorem joined (hN : Measurable N) (hi : Integrable (fun z => (N z:ℝ)) μ) :
    ContinuousOn (ratio μ N) (Icc 0 1) := by
  apply continuousOn_of_dominated (fun x _ => observed hN x) _ hi
  · exact Eventually.of_forall fun z => by unfold roll;fun_prop
  intro x hx
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_nonneg (bounded hx _).1]
    exact (bounded hx _).2

theorem ni (hN : Measurable N) (hi : Integrable (fun z => (N z:ℝ)) μ)
    (hx : x ∈ Icc (0:ℝ) 1) :
    Integrable (fun z => 1-(1-x)^(N z)) μ := by
  simpa only [scale] using (ri hN hi hx).const_mul x

theorem step_mono (hN : Measurable N) (hi : Integrable (fun z => (N z:ℝ)) μ) :
    MonotoneOn (next μ N) (Icc 0 1) := by
  intro x hx y hy hxy
  apply integral_mono (ni hN hi hx) (ni hN hi hy)
  exact fun z => sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.mpr hy.2)
    (sub_le_sub_left hxy _) (N z)) _

theorem near (hN : Measurable N) (hi : Integrable (fun z => (N z:ℝ)) μ)
    (hm : 1 < mean μ N) :
    ∃ t ∈ Ioc (0:ℝ) 1, t ≤ next μ N t := by
  have he := (joined hN hi).continuousWithinAt (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
  have hc : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < ratio μ N t := by
    have hc := he.eventually (lt_mem_nhds (show 1 < ratio μ N 0 by rwa [origin]))
    refine hc.filter_mono (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr ?_))
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with t ht hu
    exact ⟨le_of_lt ht,hu.le⟩
  obtain ⟨t,ht,hu,hl⟩ := (hc.and ((eventually_mem_nhdsWithin).and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)))).exists
  refine ⟨t,⟨hu,hl.le⟩,?_⟩
  rw [next_eq]
  exact le_mul_of_one_le_right (le_of_lt hu) ht.le

end RenewableSelfRevision.Family
