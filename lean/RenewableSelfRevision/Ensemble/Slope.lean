import RenewableSelfRevision.Ensemble.Drifting

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble.Profiles

variable {b u q v t c r : ℝ} {M i n : ℕ}

theorem log_slope (ht : 0 < t) (hc : 0 < c) :
    Tendsto (fun n : ℕ => log (c*t^n)/(n:ℝ)) atTop (𝓝 (log t)) := by
  have hh := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop (log c)
  have he := hh.add_const (log t)
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [log_mul hc.ne' (pow_pos ht _).ne',log_pow,add_div,mul_div_cancel_left₀ _
    (show (n:ℝ) ≠ 0 by positivity)]

theorem geo_gap (ht : t ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, 0 < r-c*t^n ∧
      c/r*t^n ≤ log (r/(r-c*t^n)) ∧ log (r/(r-c*t^n)) ≤ 2*c/r*t^n := by
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).const_mul c
  rw [mul_zero] at hg
  filter_upwards [hg.eventually_lt_const (half_pos hr)] with n hn
  have hh : 0 < r-c*t^n := by linarith
  obtain ⟨hl,hu⟩ := log_cost hr hh
  rw [sub_sub_cancel] at hl hu
  refine ⟨hh,(le_of_eq (by ring)).trans hl,hu.trans ?_⟩
  have he := div_le_div_of_nonneg_left (mul_pos hc (pow_pos ht.1 n)).le
    (half_pos hr) (show r/2 ≤ r-c*t^n by linarith)
  exact he.trans_eq (by ring)

theorem slope (ht : t ∈ Set.Ioo (0:ℝ) 1) (hc : 0 < c) (hr : 0 < r) :
    Tendsto (fun n : ℕ => log (log (r/(r-c*t^n)))/(n:ℝ)) atTop (𝓝 (log t)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (log_slope ht.1 (div_pos hc hr)) (log_slope ht.1 (div_pos (by positivity : 0 < 2*c) hr)) ?_ ?_
  all_goals
    filter_upwards [geo_gap ht hc hr] with n hn
    have hh := mul_pos (div_pos hc hr) (pow_pos ht.1 n)
    exact div_le_div_of_nonneg_right (by
      first | exact log_le_log hh hn.2.1 | exact log_le_log (hh.trans_le hn.2.1) hn.2.2)
      (Nat.cast_nonneg _)

def exponent (d q : ℝ) := log (((1-d)*q)/(d*(1-q)))

theorem exponent_eq (L : Law b u q v) :
    exponent (demand b u v) q = -log (ratio b u q v) := by
  rw [exponent,←log_inv,ratio,inv_div,activity L]
  congr 1
  have he : birth b u q = ideal b u v*(1-demand b u v)*q := by
    rw [mul_one_sub,demand,mul_div_cancel₀ _ L.pos.ne',birth,ideal]
    ring
  rw [he,mul_assoc,mul_assoc, mul_div_mul_left _ _ L.pos.ne']

theorem exp_positive (L : Law b u q v) (hd : demand b u v < q) :
    0 < exponent (demand b u v) q := by
  rw [exponent_eq L]
  exact neg_pos.mpr (log_neg (ratio_ok L hd).1.1 (ratio_ok L hd).1.2)

theorem surplus_sharp (L : Law b u q v) (hd : demand b u v < q) :
    Tendsto (fun M : ℕ => log (log (ideal b u v / rho (stock b u q v M)))/(M:ℝ))
      atTop (𝓝 (-exponent (demand b u v) q)) := by
  rw [exponent_eq L,neg_neg]
  obtain ⟨c,A,hc,_,hu⟩ := drift_upper L hd
  have ht := (ratio_ok L hd).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (slope ht hc L.pos)
    (slope ht L.up L.pos) ?_ ?_
  all_goals
    filter_upwards [hu,drift_lower L hd] with M hh hl
    have hp := hl.1.trans_le hl.2.1
    have h₁ := log_pos ((one_lt_div hh.1).mpr
      (sub_lt_self _ (mul_pos hc (pow_pos ht.1 M))))
    have h₂ := log_le_log (div_pos L.pos hh.1)
      (div_le_div_of_nonneg_left L.pos.le hp hh.2.1)
    have h₃ := log_le_log (div_pos L.pos hp)
      (div_le_div_of_nonneg_left L.pos.le hl.1 hl.2.1)
    exact div_le_div_of_nonneg_right (by
      first | exact log_le_log h₁ h₂ | exact log_le_log (h₁.trans_le h₂) h₃) (Nat.cast_nonneg _)

theorem small_sup (L : Law b u q v) (hd : q < demand b u v) :
    sSup (Set.range fun M => rho (stock b u q v M)) = bid b u q v (Supply.best b u q v) ∧
    bid b u q v (Supply.best b u q v) < ideal b u v := by
  have hh := best_lub L.hb L.hu L.hq L.hv
  obtain ⟨r,_,hr,h⟩ := stock_shortage L.hb L.hu L.hq L.hv hd
  exact ⟨hh.csSup_eq (Set.range_nonempty _),lt_of_le_of_lt (hh.2 (by rintro _ ⟨i,rfl⟩;exact h i)) hr⟩

end RenewableSelfRevision.Ensemble.Profiles
