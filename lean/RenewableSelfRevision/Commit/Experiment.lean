import RenewableSelfRevision.Commit.Issue
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

namespace Trial
open Act RenewableSelfRevision.Predictor
variable {X : Type*} {l : Filter X} {q : X → Trial} {p : Trial}

structure Admissible (p : Trial) : Prop where
  positiveReport : 0 < p.positive
  paid : p.pre ∈ Ioc (0:ℝ) 1
  reportHi : p.reportHi ∈ Ioo (0:ℝ) 1
  reportLo : p.reportLo ∈ Ioo (0:ℝ) 1
  good : p.good ∈ Ioo (0:ℝ) 1
  bad : p.bad ∈ Ioo (0:ℝ) 1
  old : p.old ∈ Ioc (0:ℝ) 1
  turn : p.turn ∈ Ioc (0:ℝ) 1
  wait : p.wait ∈ Ioc (0:ℝ) 1
  current : p.current ∈ Ioo (0:ℝ) 1
  after : p.after ∈ Ioo (0:ℝ) 1

theorem times {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioc (0:ℝ) 1) :
    x*y ∈ Ioc (0:ℝ) 1 :=
  ⟨mul_pos hx.1 hy.1,(mul_le_of_le_one_left hy.1.le hx.2).trans hy.2⟩

theorem dot {x y : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    x*y ∈ Ioo (0:ℝ) 1 :=
  ⟨mul_pos hx.1 hy.1,(mul_le_of_le_one_left hy.1.le hx.2).trans_lt hy.2⟩

theorem laplace {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ∈ Ioc (0:ℝ) 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩

theorem admissible {H L r k h d z : ℝ} (hH : 0 < H) (hL : 0 < L)
    (hr : 0 < r) (hk : 0 < k) (hh : 0 < h) (hd : 0 < d) (hz : 0 < z) :
    Admissible (physical H L r k h d z) := by
  have ha := repair_range hH zero_le_one zero_lt_one
  have hb := repair_range hL zero_le_one zero_lt_one
  have hm := laplace (show 0 ≤ d*2 by positivity)
  have he := laplace hd.le
  have hs := laplace (show 0 ≤ d*3 by positivity)
  have ht := times hs (Ioo_subset_Ioc_self ha)
  have hw := times hm (Ioo_subset_Ioc_self (repair_range hr hh.le (by norm_num : (0:ℝ) < 2)))
  refine ⟨?_,he,ha,hb,ha,hb,hs,ht,he,
    dot hw (repair_range hk hh.le (by norm_num)),
    dot hw (repair_range (add_pos hk hz) hh.le (by norm_num))⟩
  rw [funded]
  exact div_pos (mul_pos he.1 (add_pos ha.1 hb.1)) (by norm_num)

variable (H : Admissible p)
include H

theorem entered (s m : Bool) : 0 < p.prefixMass s m := by
  unfold prefixMass
  refine mul_pos (half_pos H.paid.1) ?_
  cases s <;> cases m
  · exact sub_pos.mpr H.reportLo.2
  · exact H.reportLo.1
  · exact sub_pos.mpr H.reportHi.2
  · exact H.reportHi.1

theorem transfer (s : Bool) (a : Act) : p.route s a ∈ Ioo (0:ℝ) 1 := by
  have hv (i : Bool) : p.service i ∈ Ioc (0:ℝ) 1 := by
    cases i
    · exact Ioo_subset_Ioc_self H.bad
    exact Ioo_subset_Ioc_self H.good
  cases a
  · exact dot (times H.old (hv _)) H.current
  · exact dot (times H.turn (hv _)) H.current
  exact dot (times H.wait (times H.turn (hv _))) H.after

theorem mode : p.prefixMass true true / p.positive ∈ Ioo (0:ℝ) 1 := by
  refine ⟨div_pos (entered H _ _) H.positiveReport,(div_lt_one H.positiveReport).mpr ?_⟩
  exact lt_add_of_pos_right _ (entered H _ _)

theorem conditional (a : Act) : p.afterReport a ∈ Ioo (0:ℝ) 1 := by
  rw [posterior _ H.positiveReport]
  obtain ⟨h0,h1⟩ := mode H
  obtain ⟨ha,hb⟩ := transfer H true a
  obtain ⟨hc,hd⟩ := transfer H false a
  constructor
  · exact add_pos (mul_pos h0 ha) (mul_pos (sub_pos.mpr h1) hc)
  · linarith [mul_lt_mul_of_pos_left hb h0,mul_lt_mul_of_pos_left hd (sub_pos.mpr h1)]

end Trial
end RenewableSelfRevision.Commit
