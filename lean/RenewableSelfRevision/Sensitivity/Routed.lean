import RenewableSelfRevision.Sensitivity.Observed

/-! Supply at finite prescribed current. The comparison includes the existence
of both tolerance limits, strict loss on failure, and the explicit tests on
the actual ordered payments and every reachable inherited label. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real Transport
open scoped Topology Classical
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (M : Block S A) (J : S → A → ℝ) (o : S) (t : ℝ)

def full {Q : Law S A} (R : Routes Q V) (B : ℝ) := R.paid B o (fun _ => B)

def tests {Q : Law S A} (R : Routes Q V) := R.Cut ∧ ∀ l, Routed.load R o l ≤ 0

theorem tests_iff (R : Routes M.eigen.law V) :
    tests o R ↔ Passing M R o := by
  simp only [tests,Passing,drift,Routed.load_eq]

structure Comparison {Q : Law S A} (R : Routes Q V) (H : ℝ → List A → Prop)
    (value : ℝ) : Prop where
  free : frontier M o (fun _ _ => True) H = (value : EReal)
  free_limit : Tendsto (capRate M o (fun _ _ => True) H) (𝓝[>] 0) (𝓝 (value : EReal))
  funded_limit : Tendsto (capRate M o (full o R) H) (𝓝[>] 0) (𝓝 (frontier M o (full o R) H))
  iff_tests : frontier M o (full o R) H = (value : EReal) ↔ tests o R
  loss : ¬ tests o R → frontier M o (full o R) H < (value : EReal)

theorem supply {H : ℝ → List A → Prop} (h : Selects M J o t H)
    (R : Routes (M.tilt J t).eigen.law V) :
    Comparison M o R H (M.pressure J t - t * current M J t) := by
  rw [← rate_eq M J o t]
  have hu := unrestricted_frontier M J o t H h
  refine ⟨hu,hu ▸ frontier_limit M J o t (fun _ _ => True) H h,
    frontier_limit M J o t (full o R) H h,?_,?_⟩
  · rw [tests_iff (M.tilt J t)]
    exact prescribed_current M J o t H R h
      (fun hp _ => service_suffices _ _ _ (Routed.lower_reference _ _ _ hp))
  · intro hn
    obtain ⟨r,hr,hr',hh⟩ := uniform_loss (M.tilt J t) R o
      (mt (tests_iff _ _ _).mpr hn)
    exact frontier_of_gap M J o t (full o R) H h hr hr' hh

theorem two_sided (R : Routes (M.tilt J t).eigen.law V) :
    Comparison M o R (window M J o (current M J t)) (M.pressure J t - t * current M J t) := by
  apply supply M J o t
  rw [←rate_eq M J o t]
  exact selects_center _ _ _ _

theorem lower_threshold (R : Routes (M.tilt J t).eigen.law V) (ht : 0 ≤ t) :
    Comparison M o R (lowerWindow M J o (current M J t)) (M.pressure J t - t * current M J t) := by
  apply supply M J o t
  rw [←rate_eq M J o t]
  exact selects_lower _ _ _ _ ht

theorem unpriced_threshold {r : ℝ} (hr : r ≤ M.localMean J o) (R : Routes M.eigen.law V) :
    Comparison M o R (lowerWindow M J o r) (log M.eigen.root) := by
  have hh := supply (V := V) M J o 0 (selects_below M J o hr)
  rw [M.tilt_zero,pressure_zero,zero_mul,sub_zero] at hh
  exact hh R

theorem low_given_service (R : Routes M.eigen.law V) (hp : tests o R)
    {r : ℝ} (hr : r < M.localMean J o) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ B in atTop, ∀ n : ℕ,
      0 < survival M R o B n ∧
      M.mass o (fun w => full o R B w ∧ total M J o w ≤ r*n) n / survival M R o B n ≤
      C * exp (-c*n) := by
  obtain ⟨C,c,hC,hc,hu⟩ := low_current M J o R hr
  have hC' := zero_lt_one.trans_le hC
  let d := -(Routed.chi M R o) - 1
  obtain ⟨a,ha,hl⟩ := Routed.lower_reference M R o ((tests_iff M o R).mp hp)
    d (by unfold d; linarith)
  have ht : Tendsto (fun B : ℝ => d/B^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  have hd : 0 < M.distortion := zero_lt_one.trans_le M.distortion_ge
  have hb : 0 < M.distortion⁻¹ * a := mul_pos (inv_pos.mpr hd) ha
  have hc' : 0 < c/2 := by positivity
  refine ⟨C/(M.distortion⁻¹*a),c/2,div_pos hC' hb,hc',?_⟩
  filter_upwards [hl,physical_transfer M R o hp.1,ht.eventually
    (lt_mem_nhds (neg_neg_of_pos hc'))] with B h1 h2 h3
  intro n
  have he := (mul_le_mul_of_nonneg_left (h1 n) (inv_nonneg.mpr hd.le)).trans (h2 n).1
  rw [← mul_assoc,le_div_iff₀ (pow_pos M.eigen.pos _)] at he
  have hh : M.distortion⁻¹ * a * exp (-(c/2)*n) * M.eigen.root^n ≤ survival M R o B n := by
    refine le_trans ?_ he
    rw [mul_comm (-(c/2))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left h3.le (Nat.cast_nonneg _))) hb.le)
          (pow_pos M.eigen.pos n).le
  have hs : 0 < survival M R o B n :=
    lt_of_lt_of_le (mul_pos (mul_pos hb (exp_pos _)) (pow_pos M.eigen.pos _)) hh
  refine ⟨hs,(div_le_iff₀ hs).mpr ((hu B n).trans ?_)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh
    (mul_pos (div_pos hC' hb) (exp_pos _)).le)
  apply le_of_eq
  rw [show -c * (n:ℝ) = -(c/2)*n + -(c/2)*n by ring,exp_add]
  field_simp

end RenewableSelfRevision.Sensitivity
