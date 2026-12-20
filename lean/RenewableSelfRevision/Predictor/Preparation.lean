import RenewableSelfRevision.Predictor.Cue

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical
open RenewableSelfRevision.Learning

def noProbeYet (k b τ : ℝ) := exp (-((k+b)*τ))

def register (r h k b τ : ℝ) :=
  repair r h 1 ^ 3 * exp (-(h*τ)) *
    (repair k b τ + repair b k τ + noProbeYet k b τ * repair r h 1) *
    repair r h 1

def prepared (n : ℕ) (r h k K b τ : ℝ) :=
  (register r h k b τ * register r h K b τ)^n * repair r h 1

theorem assay_partition {k b : ℝ} (hk : 0 < k) (hb : 0 < b) (τ : ℝ) :
    repair k b τ + repair b k τ + noProbeYet k b τ = 1 := by
  rw [repair_eq _ _ _ (by positivity),repair_eq _ _ _ (by positivity),noProbeYet,add_comm b k]
  field_simp
  ring

theorem register_floor {r h k b τ : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hk : 0 < k) (hb : 0 < b) (ht : 0 < τ) :
    repair r h 1 ^ 5 * exp (-(h*τ)) ≤ register r h k b τ := by
  have he := repair_range hr hh zero_lt_one
  have hm := assay_partition hk hb τ
  have hs : repair r h 1 ≤ repair k b τ + repair b k τ + noProbeYet k b τ * repair r h 1 := by
    have hu := add_pos (repair_range hk hb.le ht).1 (repair_range hb hk.le ht).1
    nlinarith [mul_le_of_le_one_right hu.le he.2.le,
      congrArg (fun x => x * repair r h 1) hm]
  unfold register
  have h := he.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity)) h.le)
  exact le_of_eq (by ring)

theorem register_positive {r h k b τ : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hk : 0 < k) (hb : 0 < b) (ht : 0 < τ) : 0 < register r h k b τ := by
  have he := (repair_range hr hh zero_lt_one).1
  exact lt_of_lt_of_le (by positivity) (register_floor hr hh hk hb ht)

theorem funded_path (n : ℕ) {r h k K b τ : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hk : 0 < k) (hK : 0 < K) (hb : 0 < b) (ht : 0 < τ) :
    0 < prepared n r h k K b τ := by
  exact mul_pos (pow_pos (mul_pos (register_positive hr hh hk hb ht)
    (register_positive hr hh hK hb ht)) _) (repair_range hr hh zero_lt_one).1

theorem preparation (n : ℕ) {k K b τ δ : ℝ} (hk : 0 < k) (hK : 0 < K) (hb : 0 < b)
    (ht : 0 < τ) (hd : δ < 1) :
    ∀ᶠ r : ℝ in atTop, 0 < r⁻¹ ∧ δ < prepared n r r⁻¹ k K b τ := by
  have hv := repair_large (show (0:ℝ) ≤ 1 by norm_num) zero_lt_one
  have he : Tendsto (fun r : ℝ => exp (-(r⁻¹*τ))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp
      ((tendsto_inv_atTop_zero.mul_const τ).neg)
  have hc := (hv.pow 5).mul he
  have hh := ((hc.mul hc).pow n).mul hv
  simp only [one_pow,one_mul] at hh
  filter_upwards [hh.eventually (lt_mem_nhds hd),eventually_gt_atTop 1] with r hr h
  have hr' : 0 < r := by linarith
  have hs := inv_pos.mpr hr'
  have hu := repair_anti hr'.le zero_le_one (inv_lt_one_of_one_lt₀ h).le
  have hl := (repair_range hr' zero_le_one zero_lt_one).1
  have hg (x : ℝ) (hx : 0 < x) :
      repair r 1 1 ^ 5 * exp (-(r⁻¹*τ)) ≤ register r r⁻¹ x b τ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl.le hu _) (exp_pos _).le).trans
      (register_floor hr' hs.le hx hb ht)
  have hh' := register_positive hr' hs.le hk hb ht
  have hw := register_positive hr' hs.le hK hb ht
  exact ⟨hs,hr.trans_le (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (hg k hk) (hg K hK) (by positivity)
      hh'.le) _) hu hl.le (by positivity))⟩


theorem finite_training {a c k K b τ H t h σ m w : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hk : 0 < k) (hK : k < K) (hb : 0 < b) (hτ : 0 < τ) (hH : 0 < H) (ht : 0 < t)
    (hh : 0 ≤ h) (hs : σ < τ) (hcst : m < w)
    (h₁ : c * repair k H t < a * repair K H t)
    (h₂ : a * repair k H t < c * repair K H t) (C : ℕ → ℝ) :
    let u := repair k b τ
    let U := repair K b τ
    let v := repair k H t
    let V := repair K H t
    let P := probe a c u U v V (exp (-h*τ))
    let M := instructed a c V (exp (-h*σ))
    P < M ∧ ∃ n : ℕ, 0 < n ∧ ∃ r : ℝ, 0 < r ∧
      mistake n (U-u) < prepared n r r⁻¹ k K b τ ∧
      ∀ᶠ N : ℕ in atTop,
        P^N < max 0 (prepared n r r⁻¹ k K b τ - mistake n (U-u)) * M^N ∧
        C n+N*m < N*w := by
  have hu := repair_range hk hb.le hτ
  have hU := repair_range (hk.trans hK) hb.le hτ
  have hv := (repair_range hk hH.le ht).1
  have hV := (repair_range (hk.trans hK) hH.le ht).1
  have hd := sub_pos.mpr (repair_strict hk.le hb.le hτ hK)
  have he := instructed_strict ha hc hV hu.1 hU.2 h₁ h₂ hh hs.le
  obtain ⟨n,hn,hs⟩ := ((eventually_gt_atTop 0).and
    ((mistake_limit hd).eventually (gt_mem_nhds zero_lt_one))).exists
  obtain ⟨r,hr,_,h⟩ := ((eventually_gt_atTop 0).and
    (preparation n hk (hk.trans hK) hb hτ hs)).exists
  refine ⟨he,n,hn,r,hr,h,repayment ?_ he h hcst⟩
  have hl := hu.1
  have hj := hU.1
  have hl' := sub_pos.mpr hu.2
  have hj' := sub_pos.mpr hU.2
  unfold probe mix
  positivity

theorem finite_reserve (A B M P : ℝ) (N : ℕ) :
    ∃ W > (0:ℝ), B + A + N * M ≤ W ∧ B + N * P ≤ W :=
  ⟨max 1 (max (B+A+N*M) (B+N*P)),lt_of_lt_of_le zero_lt_one (le_max_left ..),
    le_max_of_le_right (le_max_left ..),le_max_of_le_right (le_max_right ..)⟩

end RenewableSelfRevision.Predictor
