import RenewableSelfRevision.ReadoutAudit.Margin

open Set Real Matrix Finset Filter Topology RenewableSelfRevision.Ensemble RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

/-- Uniform in the dry parameters. No lower bound on the number of wet
successes is built into this estimate, which is conditional on paid entry. -/
theorem common_window {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, ∀ c : Drive,
      (∀ i j, a ≤ c.tilt 1 i j) →
      (∀ i j, a ≤ c.tilt (1/2) i j) →
      a ≤ c.flip*c.q/2 →
      ∀ i, (a/2)*c.rate^n ≤ c.marked.frequent n i (n/m) ∧
        c.marked.frequent n i (n/m) ≤ a⁻¹*c.rate^n := by
  let R := 1-a^3/2
  have hh : R < 1 := sub_lt_self _ (by positivity)
  have hh' : 0 ≤ R := by
    unfold R
    linarith [pow_le_one₀ ha.le ha' (n:=3)]
  obtain ⟨d,m,hd,h,hm,h'⟩ := Marked.slack hh (z:=1/2) (by norm_num)
  have hd' := zero_lt_one.trans hd
  refine ⟨m,hm,?_⟩
  filter_upwards [suppress (K:=a⁻¹) (mul_nonneg hd'.le hh') h (half_pos ha)] with n hn
  intro c hk hz ht i
  have hK : rho (c.tilt 1) ≤ 1 := by rw [c.identity]; exact c.gap.2.le
  have hZ : rho (c.tilt (1/2)) ≤ 1 := (c.drops (by norm_num)).le.trans c.gap.2.le
  have hp := c.marked.discount (z:=1/2) (by norm_num) (c.project 1)
    (c.project (1/2)) n i (pow_nonneg hd'.le _) (h' n)
  have hs := bounds ha hk hK n i.1
  rw [c.identity] at hs
  have hu := (bounds ha hz hZ n i.1).2
  have hr := c.base_pos.trans c.gap.1
  have hv : rho (c.tilt (1/2)) ≤ R*c.rate := drop c ha hk hz ht
  have he := (mul_le_mul_of_nonneg_left (hu.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (peak_nn _ _) hv n)
    (inv_nonneg.mpr ha.le))) (pow_nonneg hd'.le n))
  rw [one_pow,mul_one,mul_pow] at hn
  rw [mul_pow] at he
  refine ⟨le_trans ?_ hp.1, hp.2.trans hs.2⟩
  linarith only [hs.1,he,mul_le_mul_of_nonneg_right hn.le (pow_nonneg hr.le n)]

end RenewableSelfRevision.ReadoutAudit
