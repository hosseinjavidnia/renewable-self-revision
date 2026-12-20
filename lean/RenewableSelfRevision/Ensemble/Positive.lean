import RenewableSelfRevision.Ensemble.Loss

open Real Set Filter Topology MeasureTheory RenewableSelfRevision.Hardware.Interrupt
noncomputable section
namespace RenewableSelfRevision.Ensemble

theorem suppress {R L K p : ℝ} (hR : 0 ≤ R) (hL : R < L) (hp : 0 < p) :
    ∀ᶠ n : ℕ in atTop, K*R^n < p*L^n := by
  have hh := hR.trans_lt hL
  have he : Tendsto (fun n : ℕ => K*(R/L)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (div_nonneg hR hh.le) ((div_lt_one hh).mpr hL)).const_mul K
  filter_upwards [he.eventually (gt_mem_nhds hp)] with n hn
  rwa [div_pow,←mul_div_assoc,div_lt_iff₀ (pow_pos hh n)] at hn

theorem frequency {a T : ℝ} (hT : a < T) :
    ∃ z c : ℝ, z ∈ Ioc (0:ℝ) 1 ∧ 1 < c ∧ c*price z a 1 < T ∧
      ∃ m : ℕ, 0 < m ∧ 1 ≤ z*c^m := by
  have he : Continuous (fun x : ℝ => (1+x)*price x a 1) := by unfold price;fun_prop
  obtain ⟨z,hz,h⟩ := ((show ∀ᶠ z : ℝ in 𝓝[>] 0, z ∈ Ioo (0:ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one).and (he.continuousWithinAt.eventually
      (gt_mem_nhds (show (1+(0:ℝ))*price 0 a 1 < T by simpa [price])))).exists
  have hc : 1 < 1+z := by linarith [hz.1]
  obtain ⟨m,hm,hh⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_pow_atTop_atTop_of_one_lt hc).eventually (eventually_ge_atTop (1/z)))).exists
  exact ⟨z,1+z,⟨hz.1,hz.2.le⟩,hc,h,m,hm,(div_le_iff₀' hz.1).mp hh⟩

namespace Grip

theorem test32 :
    1 ≤ (0.5:ℝ)*1.023^32 ∧ (1.023:ℝ)*price 0.5 0.5 1 < 0.77 := by
  norm_num [price]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- At most one counted change per time. Work with the prefix event on
the actual probability space, restricting to the keep-powered histories. -/
theorem frequent {L p : ℝ} (hp : 0 < p) (hL : 1/2 < L)
    (F : ℕ → Set Ω) (T : ℕ → ℕ → Set Ω) (w : ℕ → List (Event Ω))
    (hw : ∀ n, (w n).length = n)
    (hh : ∀ n, bound μ 0.5 1 univ (w n))
    (he : ∀ n k, F n ⊆ passed univ (w n) k ∪ T n k)
    (hf : ∀ n, p*L^n ≤ μ.real (F n)) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, p/2*L^n ≤ μ.real (T n (n/m)) := by
  obtain ⟨z,c,hz,hc,hl,m,hm,he'⟩ := frequency hL
  have hu : 0 ≤ price z (1/2) 1 := by unfold price; linarith [hz.1,hz.2]
  have hb : 0 ≤ c := zero_le_one.trans hc.le
  refine ⟨m,hm,?_⟩
  filter_upwards [suppress (K:=1) (mul_nonneg hb hu) hl (half_pos hp)] with n hn
  have hs := sparse hz (by norm_num) (by norm_num) (hh n) (n/m)
  rw [hw] at hs
  have ht := hs.trans (rate hz.1 hc.le (show 0 ≤ price z 0.5 1 by
    norm_num at hu ⊢;exact hu) he' (Nat.div_mul_le_self _ _))
  have hg := ((hf n).trans (measureReal_mono (he n (n/m)))).trans (measureReal_union_le _ _)
  rw [show (0.5:ℝ)=1/2 by norm_num] at ht
  linarith

end Grip
end RenewableSelfRevision.Ensemble
