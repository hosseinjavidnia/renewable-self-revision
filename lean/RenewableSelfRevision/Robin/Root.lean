import RenewableSelfRevision.Robin.Exist

noncomputable section
namespace RenewableSelfRevision.Robin
open Filter Real Topology Set

inductive Ground : ℝ → ℝ → Prop where
| wave {k : ℝ} (hk : k ∈ Ioo 0 π) : Ground (beta k) (k^2)
| flat : Ground (-1) 0
| decay {k : ℝ} (hk : 0 < k) : Ground (gamma k) (-(k^2))

theorem grounded (b : ℝ) : ∃ v, Ground b v := by
  rcases lt_trichotomy (-1) b with hb|hb|hb
  · obtain ⟨k,hk,rfl⟩ := exists_trig hb
    exact ⟨_,.wave hk⟩
  · exact hb ▸ ⟨_,.flat⟩
  · obtain ⟨k,hk,rfl⟩ := exists_hyp hb
    exact ⟨_,.decay hk⟩

theorem Ground.le {a b s t : ℝ} (ha : Ground a s) (hb : Ground b t) (h : a ≤ b) : s ≤ t := by
  cases ha with
  | @wave j hj =>
    cases hb with
    | wave hk => exact pow_le_pow_left₀ hj.1.le ((beta_mono.le_iff_le hj hk).mp h) _
    | flat => exact (not_lt.mpr h (beta_gt hj)).elim
    | decay hk => exact (not_lt.mpr h ((gamma_lt hk).trans (beta_gt hj))).elim
  | flat =>
    cases hb with
    | wave hk => exact sq_nonneg _
    | flat => exact le_rfl
    | decay hk => exact (not_lt.mpr h (gamma_lt hk)).elim
  | @decay j hj =>
    cases hb with
    | wave hk => exact le_trans (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)
    | flat => exact neg_nonpos.mpr (sq_nonneg _)
    | decay hk => exact neg_le_neg (pow_le_pow_left₀ hk.le ((gamma_anti.le_iff_ge hj hk).mp h) _)

def eigen (b : ℝ) := (grounded b).choose

theorem ground (b : ℝ) : Ground b (eigen b) := (grounded b).choose_spec
theorem Ground.eq {b v : ℝ} (h : Ground b v) : eigen b = v :=
  le_antisymm ((ground b).le h le_rfl) (h.le (ground b) le_rfl)

theorem trig_eigen {k : ℝ} (hk : k ∈ Ioo 0 π) : eigen (beta k) = k^2 := (Ground.wave hk).eq
theorem hyp_eigen {k : ℝ} (hk : 0 < k) : eigen (gamma k) = -(k^2) := (Ground.decay hk).eq
theorem flat_eigen : eigen (-1) = 0 := Ground.flat.eq
theorem eigen_nonpos {b : ℝ} (hb : b ≤ -1) : eigen b ≤ 0 := (ground b).le .flat hb

end RenewableSelfRevision.Robin
