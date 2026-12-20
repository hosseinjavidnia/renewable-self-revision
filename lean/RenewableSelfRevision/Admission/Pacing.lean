import RenewableSelfRevision.Admission.Posterior
import RenewableSelfRevision.Admission.Allocation
noncomputable section
namespace RenewableSelfRevision.Admission
open RenewableSelfRevision.Predictor RenewableSelfRevision.Learning Set Real Filter Topology
open scoped Classical
variable (P : Plan)

def epoch := (P.d - 2*P.t)/2

theorem clock :
    0 < epoch P ∧ epoch P + 2*P.t + epoch P = P.d ∧ epoch P < P.d := by
  unfold epoch
  have hh := P.ht
  exact ⟨by linarith [hh.2,P.hd.1], by ring, by linarith [hh.1,P.hd.1]⟩

def ready (M : ℕ) (r : ℝ) := repair r 0 (epoch P / M) ^ M

theorem attainable {M : ℕ} (hm : 0 < M) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ r : ℝ in atTop,
      0 < r ∧ ready P M r ∈ Ioc (0:ℝ) 1 ∧ 1-c < ready P M r := by
  have ht := div_pos (clock P).1 (show 0 < (M:ℝ) by positivity)
  have he : Tendsto (ready P M) atTop (𝓝 1) := by
    simpa only [one_pow] using (repair_large le_rfl ht).pow M
  filter_upwards [eventually_gt_atTop 0,he.eventually (lt_mem_nhds (show 1-c < 1 by linarith))]
    with r hr h
  have hh := repair_range hr le_rfl ht
  exact ⟨hr,⟨pow_pos hh.1 M,pow_le_one₀ hh.1.le hh.2.le⟩,h⟩

/-- The incomplete diagnostic contributes its priced no-op. The last
completed exposure is distinct from finishing the computation prefix. -/
def abort (p : ℝ) := mix p (plain lowRate) (plain highRate)

def actual (x : Bits P.n) (p b : ℝ) :=
  b * conditionalTest P x p (epoch P) + (1-b) *
    mix (shifted p (epoch P)) (calm lowRate (2-epoch P)) (calm highRate (2-epoch P))

variable {P} {p b c : ℝ} {x : Bits P.n}

theorem abort_range (hp : p ∈ Ioo (0:ℝ) 1) : 0 ≤ abort p ∧ abort p ≤ passive p := by
  unfold abort mix
  exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2.le) (exp_pos _).le)
    (mul_nonneg hp.1.le (exp_pos _).le), le_max_left ..⟩

theorem paid_identity (hp : p ∈ Ioo (0:ℝ) 1) (b : ℝ) (x : Bits P.n) :
    survived p (epoch P) * actual P x p b =
      b*benchmark P x p + (1-b)*abort p := by
  have hs := (stay hp (clock P).1.le).1
  rw [actual,conditional_eq _ _ hp (clock P).1.le,renormalize hp (clock P).1.le,
    calm_split,calm_split,abort]
  field_simp

theorem paid_interval (hp : p ∈ Ioo (0:ℝ) 1) (hx : usual P x)
    (hb : b ∈ Icc (0:ℝ) 1) (hc : 1-c ≤ b) :
    survived p (epoch P) * actual P x p b ∈
    Icc (informed p - (2*P.η+highRate*P.d+c)) 1 := by
  rw [paid_identity hp]
  obtain ⟨hl,hu⟩ := benchmark_bound (Ioo_subset_Icc_self hp) hx
  obtain ⟨ha, he⟩ := abort_range hp
  have hv := he.trans (((sub_pos.mp (premium hp).2).le).trans (informed_cap (Ioo_subset_Icc_self hp)))
  have hb' := sub_nonneg.mpr hb.2
  exact ⟨by linarith [mul_nonneg hb' ha,mul_le_of_le_one_right hb' hu],
    by linarith [mul_le_of_le_one_right hb.1 hu,mul_le_of_le_one_right hb' hv]⟩

theorem paid_gap (hp : p ∈ Ioo (0:ℝ) 1) (hx : usual P x)
    (hb : b ∈ Icc (0:ℝ) 1) (hc : 1-c ≤ b) {g : ℝ} (hg : 0 ≤ g)
    (hl : 2*P.η+highRate*P.d+c+g < informed p - passive p) :
    direct p (epoch P) + g < actual P x p b := by
  have hd := direct_upper hp (clock P).1.le
  obtain ⟨hs,hu⟩ := stay hp (clock P).1.le
  rw [le_div_iff₀ hs] at hd
  rw [←mul_lt_mul_iff_right₀ hs]
  linarith [(paid_interval hp hx hb hc).1, mul_le_of_le_one_left hg hu]

theorem choose_window {d e : ℝ} (hd : 0 < d) (he : 0 < e) {s : ℝ} (hs : 0 < s) :
    ∃ P : Plan, P.d < min d e ∧ 3*P.η+highRate*P.d+2*P.η < s := by
  let t := min (min (d/2) (e/2)) (min (1/4) (s/8))
  have ht : 0 < t := by unfold t; positivity
  have hh : t ≤ 1/4 := (min_le_right ..).trans (min_le_left ..)
  have h' : t ≤ s/8 := (min_le_right ..).trans (min_le_right ..)
  have h0 : t ≤ d/2 := (min_le_left ..).trans (min_le_left ..)
  have h1 : t ≤ e/2 := (min_le_left ..).trans (min_le_right ..)
  obtain ⟨P,hd',_,hη⟩ := finite_plan (t:=t/4) ⟨by linarith, by linarith⟩
    (show t ∈ Ioc (0:ℝ) (1/4) from ⟨ht,hh⟩) (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,by linarith⟩)
  refine ⟨P,?_⟩
  rw [hd',hη,highRate]
  exact ⟨lt_min (by linarith) (by linarith),by linarith⟩

end RenewableSelfRevision.Admission
