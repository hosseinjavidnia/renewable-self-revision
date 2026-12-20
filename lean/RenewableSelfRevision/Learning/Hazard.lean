import RenewableSelfRevision.Learning.Race
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set Real MeasureTheory

noncomputable section

namespace RenewableSelfRevision.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem discrete_tail {I : Type*} [LinearOrder I] [Countable I]
    (N : Ω → I) {a : ℝ} (ha : 0 ≤ a) :
    μ.real {ω | μ.real {v | N v ≤ N ω} ≤ a} ≤ a := by
  let J := {i | μ.real {v | N v ≤ i} ≤ a}
  let S : J → Set Ω := fun i => {v | N v ≤ i.val}
  have hh : Monotone S := fun _ _ h _ hv => le_trans hv h
  have hs : {ω | μ.real {v | N v ≤ N ω} ≤ a} ⊆ ⋃ j, S j := by
    intro ω h
    exact mem_iUnion.mpr ⟨⟨N ω,h⟩,le_rfl⟩
  apply (measureReal_mono (μ := μ) hs).trans
  rw [measureReal_def, ← ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) ha,
    hh.measure_iUnion]
  exact iSup_le fun i => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) ha).mpr i.property

/-- N is the potential count. The completed readout can select any subset of
histories. Before complete readout no rate is excluded. -/
theorem coupon_tails (N : Ω → ℕ) (read : Set Ω) {a : ℝ} (ha : 0 ≤ a) :
    μ.real (read ∩ {ω | μ.real {v | N v ≤ N ω} ≤ a/2 ∨
      μ.real {v | N ω ≤ N v} ≤ a/2}) ≤ a := by
  apply (measureReal_mono (μ := μ) inter_subset_right).trans
  have h := (measureReal_union_le (μ := μ) {ω | μ.real {v | N v ≤ N ω} ≤ a/2}
    {ω | μ.real {v | N ω ≤ N v} ≤ a/2}).trans
      (add_le_add (discrete_tail N (show 0 ≤ a/2 by positivity))
        (discrete_tail (fun ω => OrderDual.toDual (N ω)) (show 0 ≤ a/2 by positivity)))
  rw [add_halves] at h
  exact h

def repair (k h t : ℝ) := ∫ u in (0:ℝ)..t, k * exp (-((k+h)*u))

theorem repair_eq (k h t : ℝ) (hr : 0 < k+h) :
    repair k h t = k/(k+h) * (1-exp (-((k+h)*t))) := by
  let f := fun u : ℝ => -(k/(k+h)) * exp (-((k+h)*u))
  have hd : ∀ u, HasDerivAt f (k * exp (-((k+h)*u))) u := by
    intro u
    convert (((hasDerivAt_id u).const_mul (k+h)).neg.exp).const_mul (-(k/(k+h))) using 1
    simp only [id_eq, Pi.neg_apply]
    field_simp
  have he : repair k h t = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((show Continuous (fun u => k * exp (-((k+h)*u))) by fun_prop).intervalIntegrable _ _)
  rw [he]
  simp only [f, mul_zero, neg_zero, exp_zero]
  ring

theorem repair_anti {k a b t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (hab : a ≤ b) :
    repair k b t ≤ repair k a t := by
  apply intervalIntegral.integral_mono_on ht
  · exact (show Continuous (fun u => k * exp (-((k+b)*u))) by fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun u => k * exp (-((k+a)*u))) by fun_prop).intervalIntegrable _ _
  intro u hu
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right (by gcongr) hu.1))) hk

theorem repair_zero (h t : ℝ) : repair 0 h t = 0 := by simp [repair]

theorem repair_nonneg {k t : ℝ} (h : ℝ) (hk : 0 ≤ k) (ht : 0 ≤ t) : 0 ≤ repair k h t :=
  intervalIntegral.integral_nonneg ht fun _ _ => mul_nonneg hk (exp_pos _).le

theorem repair_strict {a b h t : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : 0 < t)
    (hab : a < b) : repair a h t < repair b h t := by
  have hb : 0 < b := ha.trans_lt hab
  rw [repair_eq b h t (by positivity)]
  have he : exp (-((b+h)*t)) < exp (-((a+h)*t)) := exp_lt_exp.mpr
    (neg_lt_neg (mul_lt_mul_of_pos_right (by linarith) ht))
  have hm : 0 < b/(b+h) := by positivity
  rcases ha.eq_or_lt with rfl | ha
  · rw [repair_zero]
    exact mul_pos hm (sub_pos.mpr (exp_lt_one_iff.mpr (by exact neg_neg_of_pos (by positivity))))
  rw [repair_eq a h t (by positivity)]
  have hi : a/(a+h) ≤ b/(b+h) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact (mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr (exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity))))).trans_lt (mul_lt_mul_of_pos_left (by linarith) hm)

theorem repair_mono {a b h t : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hab : a ≤ b) : repair a h t ≤ repair b h t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [repair]
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  exact (repair_strict ha hh ht hab).le

theorem envelope {l u p q r k h a b t : ℝ} (hl : 0 ≤ l) (hp : 0 ≤ p) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hr : r ∈ Icc l u) (hs : k ∈ Icc p q) (hh : h ∈ Icc a b) :
    repair (r*k) h t ∈ Icc (repair (l*p) b t) (repair (u*q) a t) := by
  have hr' := hl.trans hr.1
  have hk := hp.trans hs.1
  have hu := hr'.trans hr.2
  have hb := ha.trans (hh.1.trans hh.2)
  exact ⟨(repair_mono (mul_nonneg hl hp) hb ht (mul_le_mul hr.1 hs.1 hp hr')).trans
    (repair_anti (mul_nonneg hr' hk) ht hh.2),
    (repair_anti (mul_nonneg hr' hk) ht hh.1).trans
    (repair_mono (mul_nonneg hr' hk) ha ht (mul_le_mul hr.2 hs.2 hk hu))⟩


open Filter Topology

theorem protected_row {k h t C : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (ht : 0 < t)
    (hC : 0 < C) :
    ∃ a : ℝ, 0 < a ∧ HasDerivAt (fun x => 2*C*repair x h t-1) a k := by
  let f := fun x => x/(x+h) * (1-exp (-((x+h)*t)))
  have he : f =ᶠ[𝓝 k] (fun x => repair x h t) := by
    filter_upwards [lt_mem_nhds hk] with x hx
    exact (repair_eq x h t (by positivity)).symm
  have hh' : 0 < 1-exp (-((k+h)*t)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have hd : HasDerivAt (fun x => x/(x+h)) (h/(k+h)^2) k := by
    convert (hasDerivAt_id k).div ((hasDerivAt_id k).add_const h) (by simp; positivity) using 1
    simp
  have hi : HasDerivAt (fun x => 1-exp (-((x+h)*t)))
      (exp (-((k+h)*t))*t) k := by
    convert (((((hasDerivAt_id k).add_const h).mul_const t).neg).exp).const_sub 1 using 1
    simp
  have hg := (hd.mul hi).congr_of_eventuallyEq he.symm
  refine ⟨_,?_,(hg.const_mul (2*C)).sub_const 1⟩
  exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos (by positivity) (by positivity))

end RenewableSelfRevision.Learning


