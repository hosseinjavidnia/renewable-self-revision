import RenewableSelfRevision.Family.Survival
noncomputable section
namespace RenewableSelfRevision.Family
open MeasureTheory Filter Topology Set
open scoped Classical
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {N : Ω → ℕ} {x : ℝ}

theorem super (hN : Measurable N) (hi : Integrable (fun z => (N z:ℝ)) μ)
    (hx : x ∈ Ioc (0:ℝ) 1) (he : next μ N x = x) :
    1 ≤ mean μ N := by
  rw [next_eq] at he
  have hh : ratio μ N x = 1 := by nlinarith [hx.1]
  rw [←hh]
  exact integral_mono (ri hN hi ⟨hx.1.le,hx.2⟩) hi fun z => (bounded ⟨hx.1.le,hx.2⟩ (N z)).2

variable [IsProbabilityMeasure μ]

theorem deterministic (hN : Measurable N) (hi : Integrable (fun z => (N z:ℝ)) μ)
    (hx : x ∈ Ioc (0:ℝ) 1) (he : next μ N x = x)
    (hm : mean μ N = 1) : ∀ᵐ z ∂μ, N z = 1 := by
  rw [next_eq] at he
  have hh : ratio μ N x = 1 := by nlinarith [hx.1]
  have hr : ∀ᵐ z ∂μ, (N z:ℝ) - roll x (N z) = 0 := by
    have hu := hi.sub (ri hN hi ⟨hx.1.le,hx.2⟩)
    have hv : (0 : Ω → ℝ) ≤ᵐ[μ] (fun z => (N z:ℝ)) - (fun z => roll x (N z)) :=
      Eventually.of_forall fun z => sub_nonneg.mpr (bounded ⟨hx.1.le,hx.2⟩ _).2
    apply (integral_eq_zero_iff_of_nonneg_ae hv hu).mp
    simp only [Pi.sub_apply]
    rw [integral_sub hi (ri hN hi ⟨hx.1.le,hx.2⟩)]
    exact sub_eq_zero.mpr (hm.trans hh.symm)
  have hc : ∀ᵐ z ∂μ, (N z:ℝ) ≤ 1 := by
    filter_upwards [hr] with z hz
    by_contra! h
    have hh' : 1 < N z := by exact_mod_cast h
    linarith [strict hx (n:=N z) hh']
  have hu := (integrable_const (μ:=μ) (1:ℝ)).sub hi
  have hv : (0 : Ω → ℝ) ≤ᵐ[μ] (fun _ => (1:ℝ)) - (fun z => (N z:ℝ)) :=
    hc.mono fun _ h => sub_nonneg.mpr h
  have hz : (fun _ => (1:ℝ)) - (fun z => (N z:ℝ)) =ᵐ[μ] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hv hu).mp
    simp only [Pi.sub_apply]
    rw [integral_sub (integrable_const _) hi]
    simpa [mean] using sub_eq_zero.mpr hm.symm
  filter_upwards [hz] with z he'
  have hu' : (N z:ℝ) = 1 := (sub_eq_zero.mp he').symm
  exact_mod_cast hu'

theorem criterion {p : ℕ → ℝ}
    (hN : Measurable N) (hi : Integrable (fun z => (N z:ℝ)) μ)
    (h : ¬∀ᵐ z ∂μ, N z = 1) (hz : p 0 = 1)
    (hb : ∀ i, p i ∈ Icc (0:ℝ) 1) (hs : ∀ i, p (i+1) = next μ N (p i))
    (hl : Tendsto p atTop (𝓝 x)) :
    0 < x ↔ 1 < mean μ N := by
  constructor
  · intro hx
    have hu := isClosed_Icc.mem_of_tendsto hl (Eventually.of_forall hb)
    have ht := hl.mul ((joined hN hi x hu).tendsto.comp
      (show Tendsto p atTop (𝓝[Icc 0 1] x) from le_inf hl (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall hb)))))
    have he : next μ N x = x := by
      rw [next_eq]
      apply tendsto_nhds_unique _ ((tendsto_add_atTop_iff_nat 1).mpr hl)
      exact ht.congr (fun i => (hs i).trans (next_eq μ N (p i)) |>.symm)
    exact lt_of_le_of_ne (super hN hi ⟨hx,hu.2⟩ he)
      (fun hh => h (deterministic hN hi ⟨hx,hu.2⟩ he hh.symm))
  intro hm
  obtain ⟨t,ht,hu⟩ := near hN hi hm
  apply ht.1.trans_le
  apply ge_of_tendsto hl
  apply Eventually.of_forall
  intro i
  induction i with
  | zero => rw [hz]; exact ht.2
  | succ i ih =>
    rw [hs]
    exact hu.trans (step_mono hN hi ⟨ht.1.le,ht.2⟩ (hb i) ih)

end RenewableSelfRevision.Family
