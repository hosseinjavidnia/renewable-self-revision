import RenewableSelfRevision.Ensemble.Streams

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse RenewableSelfRevision.Size
noncomputable section
namespace RenewableSelfRevision.Ensemble.Profiles

variable {b u q v r s c C t a d : ℝ} {M n : ℕ} {F : ℕ → ℕ → ℝ}

theorem scale (hr : 0 < r) (hs : 0 < s) (n : ℕ) :
    r^n/s^n = exp (-(log (s/r))*n) := by
  rw [←div_pow,mul_comm,exp_nat_mul,Real.exp_neg,exp_log (div_pos hs hr),inv_div]

theorem bracket (L : Law b u q v) (H : Stream b u q v F)
    (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) (hC : 0 < C)
    (hl : log (ideal b u v / r) ≤ a) (hu : d ≤ log (ideal b u v / s))
    (hf : c*r^n ≤ safe b u q v M M n)
    (hp : c*r^n ≤ ((M:ℝ)+1)*safe b u q v M 1 n)
    (hh : Supply.scalar b u q v M M n ≤ C*s^n) :
    c*exp (-a*n) ≤ F M n ∧ F M n ≤ C*exp (-d*n) := by
  have he : c*exp (-a*n) ≤ c*(r^n/ideal b u v^n) := by
    rw [scale hr L.pos]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hl) (Nat.cast_nonneg _))) hc.le
  rw [←mul_div_assoc] at he
  have hw : c*exp (-a*n) ≤ strict b u q v M n :=
    he.trans (div_le_div_of_nonneg_right hf (pow_pos L.pos _).le)
  constructor
  · rcases H.lo M n with h|h
    · apply le_trans _ h
      rw [primed,←mul_div_assoc]
      exact le_min (hw.trans ((lower_stream L).hi _ _))
        (he.trans (div_le_div_of_nonneg_right hp (pow_pos L.pos _).le))
    exact hw.trans h
  apply (H.hi _ _).trans
  apply (div_le_div_of_nonneg_right hh (pow_pos L.pos n).le).trans
  rw [mul_div_assoc,scale hs L.pos]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hu) (Nat.cast_nonneg _))) hC.le

theorem balanced (L : Law b u q v) (hd : q = demand b u v) (H : Stream b u q v F) :
    Critical F (cost q) := by
  have hq := L.hq.1
  have hq' := sub_pos.mpr L.hq.2
  refine ⟨H.toService,by unfold cost;positivity,H.mono,fun δ hδ => ?_⟩
  obtain ⟨t,ht,he⟩ := critical_window L hd hδ
  have hc := cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos,ht.1],ht.2⟩)
  let C := max 2 (cos t)⁻¹
  have hC : 2 ≤ C := le_max_left ..
  have hc' : C⁻¹ ≤ 1/2 := by rw [one_div];exact inv_anti₀ (by norm_num) hC
  refine ⟨C,by linarith,?_⟩
  filter_upwards [he,critical_lower L hd,critical_upper L hd ht,
    eventually_gt_atTop (0:ℕ)] with M h hl hu hM n
  have hh : 0 < (M:ℝ)^2 := by positivity
  obtain ⟨h₁,h₂⟩ := hl.2.2 n
  refine bracket L H hl.1 hu.1 (inv_pos.mpr (by linarith)) (by linarith)
    ((le_div_iff₀' hh).mpr h.2.le) ((div_le_iff₀' hh).mpr h.1.le)
    ((mul_le_mul_of_nonneg_right hc' (pow_pos hl.1 n).le).trans h₁) ?_
    ((hu.2.2 M le_rfl n).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (pow_pos hu.1 n).le))
  rw [one_div,inv_mul_le_iff₀ (by positivity)] at h₂
  exact (mul_le_of_le_one_left (pow_pos hl.1 _).le (by linarith)).trans h₂

theorem drifting (L : Law b u q v) (hd : demand b u v < q) (H : Stream b u q v F) :
    Surplus F (exponent (demand b u v) q) := by
  refine ⟨H.toService,exp_positive L hd,H.mono,fun δ hδ _ => ?_⟩
  obtain ⟨c,A,hc,hA,hu⟩ := drift_upper L hd
  let t := ratio b u q v
  have ht := (ratio_ok L hd).1
  have h₀ := sub_pos.mpr ht.2
  let C := max (1-t)⁻¹ A
  have hC : 0 < C := hA.trans_le (le_max_right ..)
  have hc' : C⁻¹ ≤ 1-t := by
    exact (inv_le_comm₀ hC h₀).mpr (le_max_left ..)
  refine ⟨C,hC,?_⟩
  rw [exponent_eq L]
  filter_upwards [drift_lower L hd,hu,eventually_gt_atTop (0:ℕ),
    (slope ht L.up L.pos).eventually_lt_const
      (show log t < -(-log t-δ) by linarith),
    (slope ht hc L.pos).eventually_const_lt
      (show -(-log t+δ) < log t by linarith)] with M hl hh hM hl' hu' n
  have hm : 0 < (M:ℝ) := by positivity
  have h₁ := log_pos ((one_lt_div hl.1).mpr
    (sub_lt_self _ (mul_pos L.up (pow_pos ht.1 M))))
  have h₂ := log_pos ((one_lt_div hh.1).mpr
    (sub_lt_self _ (mul_pos hc (pow_pos ht.1 M))))
  refine bracket L H hl.1 hh.1 (inv_pos.mpr hC) hC
    ((log_le_iff_le_exp h₁).mp ((div_le_iff₀ hm).mp hl'.le))
    ((le_log_iff_exp_le h₂).mp ((le_div_iff₀ hm).mp hu'.le))
    ((mul_le_mul_of_nonneg_right hc' (pow_pos hl.1 _).le).trans (hl.2.2 M hM le_rfl n)) ?_
    ((hh.2.2 M le_rfl n).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (pow_pos hh.1 n).le))
  exact ((mul_le_mul_of_nonneg_right hc' (pow_pos hl.1 _).le).trans
    (hl.2.2 1 one_pos hM n)).trans (le_mul_of_one_le_left (safe_nn L _ _ _) (by simp))
end RenewableSelfRevision.Ensemble.Profiles
