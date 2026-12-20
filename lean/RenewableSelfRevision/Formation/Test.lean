import RenewableSelfRevision.Formation.Bin
open Real Set Filter Topology
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable (s : Supply) {z e : ℝ} {B : ℕ}

theorem scarce (hz : z = s.pivot) (hm : s.U/z ≤ s.D*z)
    (he : 0 < e) (hB : 0 < B) (hcost : s.b*s.q/z ≤ e*B) :
    ∃ f, s.Sub B (s.price z-e) f := by
  let g := fun k : ℕ => B+1-(k:ℝ)
  have hp := hz.symm ▸ s.pivot_range.1
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hg (k : ℕ) (hk : k ≤ B) : 0 ≤ g k := by
    unfold g
    linarith [show (k:ℝ) ≤ B by exact_mod_cast hk]
  refine ⟨_, s.sub hz.ge B hg (by unfold g; norm_num; assumption) ?_ ?_ ?_⟩
  · have hh : g (B+1) = 0 := by simp [g]
    rw [test,test,hh,zero_div]
    exact div_nonneg (hg _ le_rfl) (pow_pos hp _).le
  · rw [s.price_low hz.le]
    simp only [g, Nat.cast_zero, Nat.cast_one,sub_zero]
    have ha := mul_le_mul_of_nonneg_right (show (B:ℝ) ≤ B+1 by linarith) he.le
    rw [div_le_iff₀ hp] at hcost
    field_simp
    linarith [mul_nonneg he.le hp.le]
  · intro k hk hk'
    have h : s.correction z g k = s.D*z-s.U/z := by
      simp only [correction,g,Nat.cast_add,Nat.cast_one, Nat.cast_sub hk']
      ring
    rw [h]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he.le) (hg _ hk))
      (sub_nonneg.mpr hm)

theorem balanced (hz : s.pivot ≤ z) (hm : s.U/z = s.D*z)
    (he : 0 < e) (hB : 0 < B) (hcost : s.U/z+s.D*z ≤ e*B) :
    ∃ f, s.Sub B (s.price z-e) f := by
  let g := fun k : ℕ => (k:ℝ)*(B+1-(k:ℝ))
  have hp := s.pivot_range.1.trans_le hz
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hg (k : ℕ) (hk : k ≤ B) : 0 ≤ g k := by
    unfold g
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith [show (k:ℝ) ≤ B by exact_mod_cast hk])
  have hg1 : 0 < g 1 := by simpa [g] using hb
  refine ⟨_, s.sub hz B hg hg1 ?_ ?_ ?_⟩
  · have hh : g (B+1) = 0 := by simp [g]
    rw [test,test,hh,zero_div]
    exact div_nonneg (hg _ le_rfl) (pow_pos hp _).le
  · have hh : g 0 = 0 := by simp [g]
    rw [hh,mul_zero,mul_zero,zero_add]
    exact mul_nonneg s.hb.le (mul_nonneg s.hq.le (div_pos hg1 hp).le)
  · intro k hk hk'
    have h : s.correction z g k = -(s.U/z+s.D*z) := by
      simp only [correction,g,Nat.cast_add,Nat.cast_one, Nat.cast_sub hk', hm]
      ring
    have hg' : (B:ℝ) ≤ g k := by
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
      have h2 : (k:ℝ) ≤ B := by exact_mod_cast hk
      unfold g
      nlinarith
    rw [h]
    linarith [mul_le_mul_of_nonneg_left hg' he.le]

end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation.Supply
variable (s : Supply) {z e : ℝ} {B : ℕ}

theorem abundant (hz : z = 1) (hm : s.D*z ≤ s.U/z)
    (he : 0 < e) (hB : 0 < B) (hcost : s.U/z+s.D*z ≤ e*B) :
    ∃ f, s.Sub B (s.price z-e) f := by
  subst z
  let g := fun k : ℕ => (k:ℝ)*(2*B+1-(k:ℝ))
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  have hg (k : ℕ) (hk : k ≤ B) : 0 ≤ g k := by
    unfold g
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith [show (k:ℝ) ≤ B by exact_mod_cast hk])
  have hg1 : 0 < g 1 := by simp [g]; positivity
  refine ⟨_, s.sub s.pivot_range.2.le B hg hg1 ?_ ?_ ?_⟩
  · simp only [test,g,Nat.cast_add,Nat.cast_one,one_pow,div_one]
    exact le_of_eq (by ring)
  · have hh : g 0 = 0 := by simp [g]
    rw [hh,mul_zero,mul_zero,zero_add]
    exact mul_nonneg s.hb.le (mul_nonneg s.hq.le (div_pos hg1 one_pos).le)
  · intro k hk hk'
    have h2 : (k:ℝ) ≤ B := by exact_mod_cast hk
    have h : s.correction 1 g k =
        -(s.U/1+s.D*1) + (s.U/1-s.D*1)*(2*(B-k)+1) := by
      simp only [correction,g,Nat.cast_add,Nat.cast_one, Nat.cast_sub hk']
      ring
    have hg' : (B:ℝ) ≤ g k := by
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk'
      unfold g
      nlinarith
    rw [h]
    linarith [mul_le_mul_of_nonneg_left hg' he.le,
      mul_nonneg (sub_nonneg.mpr hm) (show (0:ℝ) ≤ 2*(B-k)+1 by linarith)]

theorem attainable {r : ℝ} (hr : r < s.price s.choice) :
    ∀ᶠ B : ℕ in atTop, ∃ f, s.Sub B r f := by
  let z := s.choice
  have ho : s.Optimal z := s.chosen
  have hp := s.pivot_range.1.trans_le ho.range.1
  let e := s.price z-r
  have he : 0 < e := sub_pos.mpr hr
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [eventually_gt_atTop 0,
    ht.eventually (eventually_ge_atTop (s.b*s.q/z/e)),
    ht.eventually (eventually_ge_atTop ((s.U/z+s.D*z)/e))] with B hB h1 h2
  rw [div_le_iff₀' he] at h1 h2
  have hh : s.price z - e = r := sub_sub_cancel _ _
  rw [← hh]
  rcases lt_trichotomy (s.U/z) (s.D*z) with h|h|h
  · exact s.scarce (ho.lower (by rw [div_lt_iff₀ hp] at h; linarith)) h.le he hB h1
  · exact s.balanced ho.range.1 h he hB h2
  · exact s.abundant (ho.upper (by rw [lt_div_iff₀ hp] at h; linarith)) h.le he hB h2

end RenewableSelfRevision.Formation.Supply
