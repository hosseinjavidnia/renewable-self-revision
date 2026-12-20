import RenewableSelfRevision.HistoricalFieldClosure.Regular

/-! Uniform geometric convergence on fixed-time slices of bounded tests. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldClosure.Interlace
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
variable {H : Type*} [MeasurableSpace H] (L : Interlace H)
variable [TopologicalSpace H] [BorelSpace H]

omit [TopologicalSpace H] [BorelSpace H] in
theorem sector_le (t : ℝ) (n : ℕ) (x : H) (f : H → ℝ) (hu : ∀ y, f y ≤ 1) :
    (∫⁻ y, ENNReal.ofReal (f y) ∂L.sector t n x) ≤ L.iter t n x univ := by
  have he (y : H) : ENNReal.ofReal (f y) ≤ 1 :=
    (ENNReal.ofReal_le_ofReal (hu y)).trans_eq ENNReal.ofReal_one
  refine le_trans (lintegral_mono he) ?_
  rw [lintegral_const,one_mul,sector,Kernel.comp_apply' _ _ _ MeasurableSet.univ]
  have hs (y : H) : L.silent t y univ ≤ 1 :=
    (le_self_add (a:=L.silent t y univ) (b:=L.first t y univ)).trans_eq (L.normalized t y)
  simpa only [lintegral_const,one_mul] using lintegral_mono (μ:=L.iter t n x) hs

theorem regular_total (h : L.Regular) {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    (j : Y → H) (hj : Continuous j) (hz : ∀ y, L.now (j y) = 0)
    {f : H → ℝ} (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ g : Y → ℝ, Continuous g ∧ (∀ y, 0 ≤ g y) ∧
      ∀ y, ENNReal.ofReal (g y) = ∫⁻ z, ENNReal.ofReal (f z) ∂L.total t (j y) := by
  choose v hc hv he using (fun n => L.regular_sector h hf hp t n)
  let q := 1-exp (-(L.B*(t-0)))
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hb : 0 ≤ L.B := (L.bound (j y)).1.trans (L.bound (j y)).2
  have hn : 0 ≤ q := sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hb (sub_nonneg.mpr ht))))
  have hq : q < 1 := sub_lt_self _ (exp_pos _)
  have bd (n : ℕ) (x : Y) : v n (j x) ≤ q^n := by
    apply (ENNReal.ofReal_le_ofReal_iff (pow_nonneg hn n)).mp
    rw [he n (j x),ENNReal.ofReal_pow hn]
    exact (L.sector_le t n _ _ hu).trans (L.iter_bound _ _ _ _ (hz x).ge)
  have hs := summable_geometric_of_lt_one hn hq
  let g (x) := ∑' n, v n (j x)
  have hg : Continuous g := continuous_tsum (f:=fun i x => v i (j x))
    (fun n => (hc n).comp hj) hs (fun n x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hv n _)]
      exact bd _ _)
  refine ⟨g,hg,fun x => tsum_nonneg (fun n => hv n _),fun x => ?_⟩
  have hsum : Summable (fun n => v n (j x)) := hs.of_nonneg_of_le (fun n => hv n _)
    (fun n => bd n x)
  unfold g
  rw [ENNReal.ofReal_tsum_of_nonneg (fun n => hv n _) hsum,
    total,Kernel.sum_apply,lintegral_sum_measure]
  exact tsum_congr fun n => he n _

end RenewableSelfRevision.HistoricalFieldClosure.Interlace
