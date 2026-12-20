import RenewableSelfRevision.Stroke.Asymptotic
import RenewableSelfRevision.Multiplier.Curve

/-! Compactness and minimisation, with separate endpoint calculations. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)
variable {p : ℕ → ℕ} {u k : ℕ → ℝ} {l K : ℝ}

theorem representation (hr : 0 < ρ.val) :
    curve ρ l = Multiplier.value (ρ.val^2) (ρ.val*l) := by
  rw [curve,Multiplier.value]
  field_simp

theorem curve_eq (hl : 0 ≤ l) (hm : ∀ t, 0 ≤ t → curve ρ t ≤ curve ρ l) :
    curve ρ l = Multiplier.K (ρ.val^2) := by
  rcases ρ.property.1.eq_or_lt with h|h
  · have hh := hm 0 le_rfl
    simp [curve,Multiplier.K,← h,Multiplier.eigen_zero] at hh ⊢
    linarith [sq_nonneg l]
  have hq : 0 < ρ.val^2 := by positivity
  apply le_antisymm
  · rw [representation ρ h]
    exact Multiplier.value_le hq (by nlinarith [ρ.property.2]) (mul_nonneg h.le hl)
  · apply Multiplier.K_le hq
    intro b hb
    have hh := hm (b/ρ.val) (div_nonneg hb h.le)
    rwa [representation ρ h,mul_div_cancel₀ _ h.ne'] at hh

theorem limit_best (hp : Tendsto p atTop atTop) (hr : ρ.val < 1)
    (hu : scaled p (fun n => pick ρ (p n)) l) :
    Tendsto (fun n => (p n:ℝ)^2*rate ρ (p n)) atTop (𝓝 (-(Multiplier.K (ρ.val^2))/2)) := by
  have hb := hp.eventually (eventually_gt_atTop 0)
  have hs := hb.mono fun n hn => (attained ρ hr hn).1
  have hl : 0 ≤ l := ge_of_tendsto hu (hs.mono fun n hn =>
    mul_nonneg (Nat.cast_nonneg _) hn)
  have hmin := limit_trial ρ hp hu hs
  have hc : curve ρ l = Multiplier.K (ρ.val^2) := by
    refine curve_eq ρ hl fun t ht => ?_
    let v := fun n => t/(p n:ℝ)
    have hscaled : scaled p v t := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hb] with n hn
      exact (mul_div_cancel₀ t (by positivity : (p n:ℝ) ≠ 0)).symm
    have hv := limit_trial ρ hp hscaled (.of_forall fun n => div_nonneg ht (Nat.cast_nonneg _))
    have hh : -(curve ρ l)/2 ≤ -(curve ρ t)/2 := by
      apply le_of_tendsto_of_tendsto hmin hv
      filter_upwards [hb] with n hn
      exact mul_le_mul_of_nonneg_left ((attained ρ hr hn).2.2.2 ⟨v n,rfl⟩) (sq_nonneg _)
    linarith
  rw [hc] at hmin
  exact hmin.congr' (hb.mono fun n hn => by dsimp only; rw [interior_value ρ hr hn])

theorem interpolation :
    Tendsto (fun B : ℕ => (B:ℝ)^2*rate ρ B) atTop (𝓝 (-(Multiplier.K (ρ.val^2))/2)) := by
  rcases ρ.property.2.eq_or_lt with h|h
  · rw [h,one_pow,Multiplier.K_one]
    refine (cosine_log tendsto_id (scaled_high tendsto_id)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with B hB
    rw [show rate ρ B = log (cos (high B)) from (pressure_inf ρ hB).unique (terminal ρ h hB)]
    rfl
  · apply tendsto_of_subseq_tendsto
    intro v hv
    have hh : ∀ᶠ n in atTop, v n * pick ρ (v n) ∈ Set.Icc (0:ℝ) (bound ρ) := by
      filter_upwards [hv.eventually (eventually_gt_atTop 0)] with n hn
      have ht := attained ρ h hn
      exact ⟨mul_nonneg (Nat.cast_nonneg _) ht.1,ht.2.1⟩
    obtain ⟨l,_,w,hw,ht⟩ := isCompact_Icc.tendsto_subseq' hh.frequently
    exact ⟨w,limit_best ρ (l:=l) (hv.comp hw.tendsto_atTop) h ht⟩

end RenewableSelfRevision.Stroke
