import RenewableSelfRevision.Admission.Programme
noncomputable section
namespace RenewableSelfRevision.Admission
open RenewableSelfRevision.Predictor RenewableSelfRevision.Learning Set Real Filter Topology
open scoped Classical
variable (P : Plan)

def loss (ζ η ξ ε δ : ℝ) := ζ + η + ξ + ε + 2*highRate*δ

theorem prospective {p ζ δ η ξ ε d : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (hz : 0 < ζ) (hd : 0 < δ) (hη : 0 < η) (hξ : 0 < ξ) (hε : 0 < ε) (hd' : 0 < d)
    (hg : loss ζ η ξ ε d < informed p - passive p) :
    ∃ Q : Plan, Q.d < δ ∧ epoch Q < d ∧ Q.η < ε ∧
      ∀ M : ℕ, 0 < M → ∀ᶠ rD : ℝ in atTop,
        0 < rD ∧ 1-Q.η < ready Q M rD ∧
        ∃ w : ℚ, 0 < w ∧ ∀ᶠ n : ℕ in atTop,
          ∀ E : ℕ, 0 < E → ∀ᶠ rE : ℝ in atTop,
            0 < rE ∧ 1-ε < ready Q E rE ∧
            informed p - loss ζ η ξ ε d ≤
              total Q p ξ (ready Q E rE) (ready Q M rD) w n ∧
            passive p < informed p - loss ζ η ξ ε d := by
  obtain ⟨Q,hQ,hc⟩ := choose_window hd hd' (lt_min hz hε)
  obtain ⟨hz',hε'⟩ := lt_min_iff.mp hc
  have hh := mul_pos (show 0 < highRate by norm_num [highRate]) Q.hd.1
  have he : Q.η < ε := by linarith [Q.he.1]
  have hl : ζ+η < loss ζ η ξ ε d := by
    unfold loss
    linarith [mul_pos (show 0 < highRate by norm_num [highRate]) hd']
  let a := min (η/5) 1
  have ha : a ∈ Ioc (0:ℝ) 1 := ⟨by unfold a; positivity,min_le_right ..⟩
  have ha' : 5*a ≤ η := by linarith [show a ≤ η/5 from min_le_left ..]
  refine ⟨Q, hQ.trans_le (min_le_left ..),
    (clock Q).2.2.trans (hQ.trans_le (min_le_right ..)),he,fun M hm => ?_⟩
  filter_upwards [attainable Q hm Q.he.1] with rD hhD
  obtain ⟨hD,hb,hb'⟩ := hhD
  have gap (x : Bits Q.n) (hx : usual Q x) :
      direct p (epoch Q) < actual Q x p (ready Q M rD) := by
    have := paid_gap hp hx (Ioc_subset_Icc_self hb) hb'.le (le_refl 0)
      (by linarith [Q.he.1] : 2*Q.η + highRate*Q.d + Q.η + 0 < informed p - passive p)
    simpa using this
  obtain ⟨w, hw, hcal⟩ := finite_calibration Q hp hξ gap a
  refine ⟨hD,hb',w,hw,?_⟩
  filter_upwards [hcal,eventually_gt_atTop 0] with n hn hn'
  intro E hE
  filter_upwards [attainable Q hE Q.he.1] with rE h
  obtain ⟨hr,hu,hv⟩ := h
  have h0 := total_floor hp (Ioc_subset_Icc_self hu) (Ioc_subset_Icc_self hb) hv.le hb'.le
    ha hn' (fun u h => (hn u h).2)
  unfold common at h0
  exact ⟨hr, by linarith, by linarith, by linarith⟩

end RenewableSelfRevision.Admission
