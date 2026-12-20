import RenewableSelfRevision.Learning.Attainment
import RenewableSelfRevision.Learning.Difference
import RenewableSelfRevision.Learning.Gradient

open Set Topology Filter

noncomputable section

namespace RenewableSelfRevision.Learning

open Real

theorem radius_tends {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) :
    Tendsto (fun n : ℕ => radius δ n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 2 * log (4/δ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n : ℕ => 2 * log (2*n*(n+1 : ℝ)/δ) / n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto
      (fun n : ℕ => 2 * log (4/δ) / n + 4*(log n / n)) atTop (𝓝 0) by
        simpa using h2.add (h1.const_mul 4))
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hh : 1 ≤ 2*n*(n+1 : ℝ)/δ := by rw [le_div_iff₀ hd]; nlinarith
      exact div_nonneg (mul_nonneg (by norm_num) (log_nonneg hh)) (by positivity)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
      have hpos : (0:ℝ) < n := by linarith
      have hi : log (2*n*(n+1 : ℝ)/δ) ≤ log ((4/δ)*n^2) := by
        apply log_le_log (by positivity)
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by nlinarith) hd.le
      rw [log_mul (by positivity) (by positivity), log_pow] at hi
      norm_num at hi
      rw [← mul_div_assoc, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
  simpa only [radius, sqrt_zero] using h3.sqrt

def bias (M a b h : ℝ) := (a+b)/(2*h) + M*h^2/6

def derivativeWidth (M a b h V δ : ℝ) (n : ℕ) :=
  V * radius δ n / h + bias M a b h

theorem derivative_limit {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1) (M a b h V : ℝ) :
    Tendsto (derivativeWidth M a b h V δ) atTop (𝓝 (bias M a b h)) := by
  simpa [derivativeWidth] using (((radius_tends hd hu).const_mul V).div_const h).add_const
    (bias M a b h)

/-- A finite collection of derivative rows must share the same feasible choice
of perturbations when the physical implementation couples their settings.
A choice may be a whole schedule of separate offsets. -/
theorem derivative_precision_iff {I H : Type*} [Finite I]
    (M V δ : I → ℝ) (a b step : I → H → ℝ)
    (hp : ∀ i j, 0 < step i j) (hv : ∀ i, 0 ≤ V i)
    (hd : ∀ i, 0 < δ i) (hu : ∀ i, δ i ≤ 1) :
    (∀ ε > (0:ℝ), ∃ j n, 0 < n ∧ ∀ i, derivativeWidth (M i) (a i j) (b i j)
      (step i j) (V i) (δ i) n < ε) ↔
    (∀ ε > (0:ℝ), ∃ j, ∀ i, bias (M i) (a i j) (b i j) (step i j) < ε) := by
  constructor
  · intro h ε he
    obtain ⟨j,n,_,hn⟩ := h ε he
    exact ⟨j, fun i => lt_of_le_of_lt (le_add_of_nonneg_left
      (div_nonneg (mul_nonneg (hv i) (sqrt_nonneg _)) (hp i j).le)) (hn i)⟩
  · intro h ε he
    obtain ⟨j,hj⟩ := h ε he
    have hh := eventually_all.mpr fun i => (derivative_limit (hd i) (hu i) _ _ _ _ (V i)).eventually
      (gt_mem_nhds (hj i))
    obtain ⟨n,hn,hi⟩ := ((eventually_gt_atTop 0).and hh).exists
    exact ⟨j,n,hn,hi⟩


theorem matched_finite {I : Type*} [Finite I]
    (M V δ : I → ℝ) (hd : ∀ i, 0 < δ i) (hu : ∀ i, δ i ≤ 1) {ε hmax : ℝ}
    (he : 0 < ε) (hh : 0 < hmax) :
    ∃ h : ℚ, 0 < h ∧ (h:ℝ) < hmax ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ i,
      derivativeWidth (M i) 0 0 h (V i) (δ i) n < ε := by
  have hb : ∀ i, ∀ᶠ h in 𝓝 (0:ℝ), bias (M i) 0 0 h < ε := by
    intro i
    have hc : Continuous (fun h => M i*h^2/6) := by fun_prop
    have hz : M i*(0:ℝ)^2/6 < ε := by simpa
    simpa [bias] using (hc.tendsto 0).eventually (gt_mem_nhds hz)
  have hc : ∀ᶠ h in 𝓝 (0:ℝ), ∀ i, bias (M i) 0 0 h < ε := eventually_all.mpr hb
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds hc)
  obtain ⟨h,h0,h1⟩ := exists_rat_btwn (lt_min (show 0 < r from hr) hh)
  have hi := hr' ⟨h0,(lt_min_iff.mp h1).1⟩
  have hs := eventually_all.mpr fun i => (derivative_limit (hd i) (hu i) _ _ _ _ (V i)).eventually
    (gt_mem_nhds (hi i))
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  exact ⟨h,by exact_mod_cast h0,(lt_min_iff.mp h1).2,N+1,Nat.succ_pos _,fun n hn =>
    hN n (Nat.le_trans (Nat.le_succ _) hn)⟩

/-- At fixed h a positive transfer floor cannot be erased by sample count. -/
theorem derivative_floor (M a b h V δ : ℝ) (n : ℕ)
    (hh : 0 < h) (hv : 0 ≤ V) :
    bias M a b h ≤ derivativeWidth M a b h V δ n :=
  le_add_of_nonneg_left (div_nonneg (mul_nonneg hv (sqrt_nonneg _)) hh.le)

/-- Strict separation of the fitted and true gradient component is verified
by the actual four-row error sum, allowing all signs of the physical bias. -/
theorem paid_gradient_sign {I : Type*} [Fintype I] (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : I → ℝ → ℝ) (h : ℝ) (h0 : 0 < h) (M xp xm sp sm a b V r : I → ℝ)
    (hf : ∀ i, ContDiff ℝ 3 (f i))
    (hd : ∀ i, ∀ x ∈ Icc (-h) h, |iteratedDeriv 3 (f i) x| ≤ M i)
    (tp : ∀ i, |sp i - f i h| ≤ a i) (tm : ∀ i, |sm i - f i (-h)| ≤ b i)
    (ep : ∀ i, |xp i - sp i| ≤ 2*V i*r i) (em : ∀ i, |xm i - sm i| ≤ 2*V i*r i)
    (he : ∑ i, w i * (2*V i*r i/h + (a i+b i)/(2*h) + M i*h^2/6) <
      |gradient w (fun i => deriv (f i) 0)|) :
    let G := gradient w (fun i => deriv (f i) 0)
    let G' := gradient w (fun i => (xp i - xm i)/(2*h))
    (0 < G ∧ 0 < G') ∨ (G < 0 ∧ G' < 0) :=
  stored_sign (weighted_error _ _ _ _ hw fun i =>
    paid_difference h0 (hf i) (hd i) (tp i) (tm i) (ep i) (em i)) he

end RenewableSelfRevision.Learning
