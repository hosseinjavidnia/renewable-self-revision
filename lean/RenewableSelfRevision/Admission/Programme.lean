import RenewableSelfRevision.Admission.Assay
noncomputable section
namespace RenewableSelfRevision.Admission
open RenewableSelfRevision.Predictor RenewableSelfRevision.Learning Set Real Filter Topology
open scoped Classical
variable (P : Plan)

variable {n : ℕ}

/-- Only the gate uses the data u,x. Prefix time has been charged to the
entire programme. No-op after a covered refusal or a timeout is included. -/
def execute (p ξ e b : ℝ) (r : ℚ) (u : Runs n) (x : Bits P.n) :=
  if available P x p ξ u r then
    e * (survived p (epoch P) * actual P x p b) + (1-e)*abort p
  else abort p

def total (p ξ e b : ℝ) (r : ℚ) (n : ℕ) :=
  expectation (training (reference b) n) fun u =>
    expectation (coins P.n (coupon P.t lowRate)) fun x => execute P p ξ e b r u x

variable {P} {p ξ e b c : ℝ} {r : ℚ}

theorem certificate {u : Runs n} {x : Bits P.n}
    (h : available P x p ξ u r) (hc : reference b ∈ readBox u r) :
    direct p (epoch P) < actual P x p b ∧
    ∃ l : ℚ, l < actual P x p b ∧ actual P x p b - ξ < l := by
  obtain ⟨l,u',hl,hh⟩ := h.1
  obtain ⟨hw,hf⟩ := hh _ hc
  rw [(fixed_rule P x p b).2] at hw
  rw [(fixed_rule P x p b).1] at hf
  exact ⟨hw.trans ((Rat.cast_lt.mpr hl).trans hf.1),l,hf⟩

theorem execute_nonneg (hp : p ∈ Ioo (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (ξ : ℝ) (r : ℚ) (u : Runs n) (x : Bits P.n) :
    0 ≤ execute P p ξ e b r u x := by
  have ha := (abort_range hp).1
  rw [execute]
  split
  · rw [paid_identity hp]
    exact add_nonneg (mul_nonneg he.1 (add_nonneg
      (mul_nonneg hb.1 (benchmark_nonneg (Ioo_subset_Icc_self hp) x))
      (mul_nonneg (sub_nonneg.mpr hb.2) ha))) (mul_nonneg (sub_nonneg.mpr he.2) ha)
  exact ha

def common (P : Plan) (p : ℝ) := informed p - (2*P.η+highRate*P.d+2*P.η)

theorem execute_low (hp : p ∈ Ioo (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (he' : 1-P.η ≤ e) (hb' : 1-P.η ≤ b)
    {u : Runs n} {x : Bits P.n} (hx : usual P x) (h : available P x p ξ u r) :
    common P p ≤ execute P p ξ e b r u x := by
  obtain ⟨hl,hu⟩ := paid_interval hp hx hb hb'
  rw [execute,if_pos h,common]
  have hz := sub_nonneg.mpr he.2
  linarith [mul_nonneg hz (abort_range hp).1,mul_le_of_le_one_right hz hu]

theorem total_floor (hp : p ∈ Ioo (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (he' : 1-P.η ≤ e) (hb' : 1-P.η ≤ b)
    {η : ℝ} (hη : η ∈ Ioc (0:ℝ) 1) (hn : 0 < n)
    (h : ∀ u : Runs n, calibrates (reference b) η u →
      ∀ x, usual P x → available P x p ξ u r) :
    common P p - P.η - 5*η ≤ total P p ξ e b r n := by
  have hv := reference_bits hb
  have ha := training_law _ hv n
  have hk := Ioo_subset_Icc_self (coupon_range P.ht.1 (show 0 < lowRate by norm_num [lowRate]))
  have hc := coins_law P.n hk
  have hnn := execute_nonneg (P:=P) (n:=n) hp he hb ξ r
  have hu : common P p ≤ 1 := by
    unfold common
    linarith [informed_cap (Ioo_subset_Icc_self hp),
      mul_nonneg (show 0 ≤ highRate by norm_num [highRate]) P.hd.1.le, P.he.1]
  have hg (u : Runs n) (hu' : calibrates (reference b) η u) :
      common P p - P.η ≤ expectation (coins P.n (coupon P.t lowRate))
        (fun x => execute P p ξ e b r u x) :=
    fixed_coins_floor hk P.hn hu P.he (le_refl 1) (hnn u)
      fun x hx => execute_low hp he hb he' hb' hx (h u hu' x hx)
  let a := fun u : Runs n => if calibrates (reference b) η u then training (reference b) n u else 0
  have h₀ : ∑ u, a u ≤ 1 := by
    apply le_trans _ ha.sum.le
    apply Finset.sum_le_sum
    intro u _
    unfold a
    split
    · exact le_rfl
    exact ha.nn u
  have h₁ : 1 - 5*η ≤ ∑ u, a u := calibrated_mass hv hη hn
  have hl : common P p-P.η ≤ 1 := by linarith [P.he.1]
  refine le_trans (b := (∑ u, a u) * (common P p-P.η)) ?_ ?_
  · linarith [mul_le_of_le_one_right (sub_nonneg.mpr h₀) hl]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u _
  unfold a
  split
  · rename_i h'
    exact mul_le_mul_of_nonneg_left (hg u h') (ha.nn u)
  rw [zero_mul]
  exact mul_nonneg (ha.nn _) (Finset.sum_nonneg fun x _ => mul_nonneg (hc.nn x) (hnn u x))

end RenewableSelfRevision.Admission
