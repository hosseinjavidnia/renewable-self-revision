import RenewableSelfRevision.Triangle.LogRates

noncomputable section
namespace RenewableSelfRevision.Triangle
open Finset Filter Real Topology
open scoped Classical

def CurrentLimit (b : ℕ) (d : Bool) (r : ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 < mass (events b d ε n) n) ∧
  Tendsto (fun ε => limsup (currentRate b d ε) atTop) (𝓝[>] 0) (𝓝 (log r)) ∧
  Tendsto (fun ε => liminf (currentRate b d ε) atTop) (𝓝[>] 0) (𝓝 (log r))

theorem log_term (x y : ℝ) :
    Tendsto (fun n : ℕ => x + y / n) atTop (𝓝 x) := by
  simpa only [add_zero] using (tendsto_const_nhds (x := x)).add
        ((tendsto_const_nhds (x := y)).div_atTop tendsto_natCast_atTop_atTop)

theorem log_term₂ (x y : ℝ) :
    Tendsto (fun n : ℕ => x + (y - 2*log n) / n) atTop (𝓝 x) := by
  have h : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 (0:ℝ)) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  simp_rw [sub_div, mul_div_assoc, ← add_sub_assoc]
  simpa only [mul_zero,sub_zero] using (log_term x y).sub (h.const_mul 2)

theorem window {ε : ℝ} (he : 0 < ε) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, x ≤ n * ε :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const he).eventually (eventually_ge_atTop _)

theorem lowerA {b : ℕ} (hb : 0 < b) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    0 < ((events b false ε n).card:ℝ) ∧
      log (factorA b) + c / n ≤ currentRate b false ε n := by
  obtain ⟨c,hc,h⟩ := clean_lower b
  refine ⟨log c,fun ε he => ?_⟩
  filter_upwards [eventually_gt_atTop 0,window he b] with n hn hw
  exact log_lower hn hc (factorA_pos hb)
    ((h n).trans (Nat.cast_le.mpr (card_le_card (clean_band b n hw))))

theorem lowerB {b : ℕ} (hb : 0 < b) :
    ∃ c : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    0 < ((events b true ε n).card:ℝ) ∧
      log (factorB b) + (c - 2*log n) / n ≤ currentRate b true ε n := by
  obtain ⟨c,_,hc,_,h⟩ := live_bounds b
  refine ⟨2*log c - (2*b+1)*|log (4*factorB b)|,fun ε he => ?_⟩
  filter_upwards [eventually_ge_atTop (2*b),window he 1] with n hn hw
  let m := (n-2*b)/2
  let p := (n-2*b)%2
  have hp : p ≤ 1 := by unfold p; omega
  have e : n = 2*m+2*b+p := by unfold p m; omega
  exact paired_estimate hb hp e hc (h m).1 hw

theorem between {f l u : ℕ → ℝ} {a z : ℝ}
    (hl : Tendsto l atTop (𝓝 a)) (hu : Tendsto u atTop (𝓝 z))
    (hf : l ≤ᶠ[atTop] f) (hg : f ≤ᶠ[atTop] u) :
    a ≤ liminf f atTop ∧ liminf f atTop ≤ limsup f atTop ∧ limsup f atTop ≤ z := by
  have hi := hu.isBoundedUnder_le.mono_le hg
  have lo := hl.isBoundedUnder_ge.mono_ge hf
  exact ⟨hl.liminf_eq.ge.trans (liminf_le_liminf hf hl.isBoundedUnder_ge
    hi.isCoboundedUnder_ge),liminf_le_limsup hi lo,
    (limsup_le_limsup hg lo.isCoboundedUnder_le hu.isBoundedUnder_le).trans hu.limsup_eq.le⟩

theorem current_first {b : ℕ} (hb : 0 < b) : CurrentLimit b false (factorA b) := by
  obtain ⟨c,lo⟩ := lowerA hb
  obtain ⟨C,_,up⟩ := current_upperA hb
  have hp := factorA_pos hb
  have upper : Tendsto (fun ε : ℝ => log (factorA b + ε/2) - ε * log ε) (𝓝[>] 0)
      (𝓝 (log (factorA b))) := by
    have q : Tendsto (fun ε : ℝ => factorA b + ε/2) (𝓝[>] 0) (𝓝 (factorA b)) := by
      simpa using (tendsto_const_nhds (x := factorA b)).add
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi (0:ℝ)))).div_const 2)
    have h := tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
    simp only [rpow_one] at h
    simpa only [sub_zero,mul_comm (log _)] using (q.log hp.ne').sub h
  have bd : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      log (factorA b) ≤ liminf (currentRate b false ε) atTop ∧
      liminf (currentRate b false ε) atTop ≤ limsup (currentRate b false ε) atTop ∧
      limsup (currentRate b false ε) atTop ≤ log (factorA b + ε/2) - ε * log ε := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))] with ε he he'
    apply between (log_term _ c) (log_term _ (log C - b*log ε))
    · exact (lo ε he).mono fun _ h => h.2
    · filter_upwards [eventually_gt_atTop 0,lo ε he] with n hn h using
        up ε he he'.le ε n hn h.1
  refine ⟨fun ε he => (lo ε he).mono fun _ h => mass_pos h.1,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (bd.mono fun _ h => h.1.trans h.2.1) (bd.mono fun _ h => h.2.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
      (bd.mono fun _ h => h.1) (bd.mono fun _ h => h.2.1.trans h.2.2)

theorem current_second_fixed {b : ℕ} (hb : 0 < b) {ε : ℝ} (he : 0 < ε) :
    Tendsto (currentRate b true ε) atTop (𝓝 (log (factorB b))) := by
  obtain ⟨c,lo⟩ := lowerB hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (log_term₂ _ c) (live_rate b).2
    ((lo ε he).mono fun _ h => h.2) ?_
  filter_upwards [lo ε he] with n h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply log_le_log (mass_pos h.1)
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (band_live ..))) (by positivity)

theorem current_second {b : ℕ} (hb : 0 < b) : CurrentLimit b true (factorB b) := by
  obtain ⟨_,lo⟩ := lowerB hb
  refine ⟨fun ε he => (lo ε he).mono fun _ h => mass_pos h.1,?_,?_⟩
  · exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ he =>
      (current_second_fixed hb he).limsup_eq.symm)
  · exact tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ he =>
      (current_second_fixed hb he).liminf_eq.symm)

end RenewableSelfRevision.Triangle
