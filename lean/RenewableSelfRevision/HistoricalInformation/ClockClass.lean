import RenewableSelfRevision.HistoricalInformation.Clock

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Real Set MeasureTheory

variable {a b k : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}

theorem close_cut (hab : a ≤ b) {c : ℝ} (hbc : b ≤ c) :
    μ.real (Ioc a b)+μ.real (Ioc b c) = μ.real (Ioc a c) := by
  rw [←measureReal_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Ioc_union_Ioc_eq_Ioc hab hbc]

theorem clock_law [NoAtoms μ] (hab : a ≤ b)
    (hm : 0 < μ.real (Ioc a b)) (hz : g 0=0)
    (hg : MonotoneOn g (Icc 0 (μ.real (Ioc a b))))
    (hd : ∀ s t u,a ≤ s → s ≤ t → t ≤ u → u ≤ b →
      g (μ.real (Ioc s u)) = g (μ.real (Ioc s t))+g (μ.real (Ioc t u))) :
    ∃ k : ℝ,0 ≤ k ∧ ∀ s t,a ≤ s → t ≤ b → g (μ.real (Ioc s t))=k*μ.real (Ioc s t) := by
  have ha : AddOn g (μ.real (Ioc a b)) := by
    intro x y hx hy hu
    obtain ⟨c,hc,d,hd',h₁,h₂⟩ := cuts μ hab hx hy hu
    rw [←h₁,←h₂,close_cut hc.1 hd'.1]
    exact hd a c d le_rfl hc.1 hd'.1 hd'.2
  have hp := hg (left_mem_Icc.mpr hm.le) (right_mem_Icc.mpr hm.le) hm.le
  rw [hz] at hp
  exact ⟨_,div_nonneg hp hm.le,fun _ _ hs ht =>
    scale hm hz ha hg ⟨measureReal_nonneg,measureReal_mono (Ioc_subset_Ioc hs ht)⟩⟩

theorem atoms {n : ℕ} (h : ℝ) (hh : 0 < h) (hz : g 0=0)
    (hg : 0 ≤ g h) (ha : ∀ i < n,g ((i+1:ℕ)*h) = g (i*h)+g h) :
    ∃ k : ℝ,0 ≤ k ∧ ∀ j ≤ n,g (j*h)=k*(j*h) := by
  refine ⟨g h/h,div_nonneg hg hh.le,fun j hj => ?_⟩
  rw [discrete hz (fun i hi => ha i (by omega)),mul_left_comm,div_mul_cancel₀ _ hh.ne']

theorem positive_scale {x : ℝ} (hx : 0 < x) (hk : 0 < k*x) : 0 < k :=
  pos_of_mul_pos_left hk hx.le

end RenewableSelfRevision.HistoricalInformation
