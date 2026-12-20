import RenewableSelfRevision.Robin.Root

noncomputable section
namespace RenewableSelfRevision.Robin
open Filter Real Topology Set

theorem Ground.lt {a b s t : ℝ} (ha : Ground a s) (hb : Ground b t) (h : a < b) : s < t := by
  cases ha with
  | @wave j hj =>
    cases hb with
    | wave hk => exact pow_lt_pow_left₀ ((beta_mono.lt_iff_lt hj hk).mp h) hj.1.le (by norm_num)
    | flat => exact (not_lt.mpr h.le (beta_gt hj)).elim
    | decay hk => exact (not_lt.mpr h.le ((gamma_lt hk).trans (beta_gt hj))).elim
  | flat =>
    cases hb with
    | wave hk => exact pow_pos hk.1 _
    | flat => exact (lt_irrefl _ h).elim
    | decay hk => exact (not_lt.mpr h.le (gamma_lt hk)).elim
  | @decay j hj =>
    cases hb with
    | wave hk => exact lt_trans (neg_neg_of_pos (pow_pos hj _)) (pow_pos hk.1 _)
    | flat => exact neg_neg_of_pos (pow_pos hj _)
    | decay hk =>
      exact neg_lt_neg (pow_lt_pow_left₀ ((gamma_anti.lt_iff_gt hj hk).mp h) hk.le (by norm_num))

theorem strictMono_eigen : StrictMono eigen :=
  fun {a b} h => (ground a).lt (ground b) h

theorem Ground.below {b t : ℝ} (h : Ground b t) : t < π ^ 2 := by
  cases h with
  | wave hk => exact pow_lt_pow_left₀ hk.2 hk.1.le (by norm_num)
  | flat => exact pow_pos pi_pos _
  | decay hk => exact lt_trans (neg_neg_of_pos (pow_pos hk _)) (pow_pos pi_pos _)

theorem realize {t : ℝ} (ht : t < π ^ 2) : ∃ b, eigen b = t := by
  rcases lt_trichotomy 0 t with hp|hp|hp
  · have hs : √t < π := (Real.sqrt_lt hp.le pi_pos.le).mpr ht
    exact ⟨_,(trig_eigen ⟨sqrt_pos.mpr hp,hs⟩).trans (sq_sqrt hp.le)⟩
  · exact ⟨_,flat_eigen.trans hp⟩
  · have hn := neg_pos.mpr hp
    exact ⟨_,(hyp_eigen (sqrt_pos.mpr hn)).trans (by rw [sq_sqrt hn.le,neg_neg])⟩

theorem continuous_eigen : Continuous eigen := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    obtain ⟨y,rfl⟩ := realize (hl.trans (ground x).below)
    exact (eventually_gt_nhds (strictMono_eigen.lt_iff_lt.mp hl)).mono fun _ h => strictMono_eigen h
  · intro r hr
    by_cases h : r < π ^ 2
    · obtain ⟨y,rfl⟩ := realize h
      exact (eventually_lt_nhds (strictMono_eigen.lt_iff_lt.mp hr)).mono fun _ h => strictMono_eigen h
    exact Eventually.of_forall fun y => (ground y).below.trans_le (le_of_not_gt h)
end RenewableSelfRevision.Robin
