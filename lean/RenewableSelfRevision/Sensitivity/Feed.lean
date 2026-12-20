import RenewableSelfRevision.Sensitivity.Balance

/-! Marginal signed supply on the actual funded system.
Changing the feed may change the payment lists. At every installed value,
the formula still requires passage of the cut and all remaining lines. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real Transport
open scoped Topology Classical
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (M : Block S A) (J : S → A → ℝ) (o : S) (t : ℝ)
    (R : Routes (M.tilt J t).eigen.law V)

def maintains (r p : ℝ) :=
  frontier M o (full o R) (window M J o r) = ((M.pressure J p - p*r : ℝ) : EReal)

abbrev returns := pull (R.mode o) J

def requested (W : R.Lift o → A → ℝ) :=
  response (ofLaw (R.lifted o)) (returns M J o t R) W (R.start o)

def unitCost (W : R.Lift o → A → ℝ) :=
  covariance (returns M J o t R) W (R.start o) (R.lifted o) /
    covariance (returns M J o t R) (returns M J o t R) (R.start o) (R.lifted o)

variable (l : R.Label o) (W : R.Lift o → A → ℝ) (f : ℝ)

theorem requested_zero : requested M J o t R W 0 = mean W (R.start o) (R.lifted o) := by
  rw [requested,response,tilt_zero,localMean_ofLaw]
  rfl

theorem single_line (h : net (R.lists o l) = fun z a => W z a - f)
    (s : ℝ) :
    maintains M J o t R (current M J (t+s)) (t+s) ↔
      R.Cut ∧ (∀ k, k ≠ l → balance (M.tilt J t) J o s R k ≤ 0) ∧
        requested M J o t R W s ≤ f := by
  rw [maintains,shifted_window]
  have hl : balance (M.tilt J t) J o s R l ≤ 0 ↔ requested M J o t R W s ≤ f := by
    rw [balance,h]
    exact feed_iff _ _ _ _ _ _
  refine and_congr_right (fun _ => ⟨fun h0 => ⟨fun k _ => h0 k,hl.mp (h0 l)⟩,?_⟩)
  intro h0 k
  by_cases hk : k = l
  · rw [hk]
    exact hl.mpr h0.2
  exact h0.1 k hk

theorem current_test (h : net (R.lists o l) = fun z a => W z a - f)
    (hp : R.Cut) (ho : ∀ k, k ≠ l → Routed.load R o k ≤ 0) :
    maintains M J o t R (current M J t) t ↔ mean W (R.start o) (R.lifted o) ≤ f := by
  have hh := single_line M J o t R l W f h 0
  rw [add_zero,requested_zero] at hh
  have he (k : R.Label o) : balance (M.tilt J t) J o 0 R k = Routed.load R o k := by
    rw [balance,response,tilt_zero,localMean_ofLaw,Routed.load_eq]
  simp only [he,hp,true_and] at hh
  exact hh.trans (and_iff_right ho)

theorem unit_cost_limit (hv : 0 < deriv (current M J) t) :
    let U := returns M J o t R
    let Q := R.lifted o
    let z := R.start o
    0 < covariance U U z Q ∧
    Tendsto (fun n : ℕ => finiteCov U W z Q n / n) atTop (𝓝 (covariance U W z Q)) ∧
    Tendsto (fun n : ℕ => finiteCov U U z Q n / n) atTop (𝓝 (covariance U U z Q)) ∧
    Tendsto (fun n : ℕ => (finiteCov U W z Q n / n) /
      (finiteCov U U z Q n / n)) atTop (𝓝 (unitCost M J o t R W)) := by
  intro U Q z
  have hh := pull_curvature M Q (R.mode o) J t (routed_projection _ R o)
  have he : deriv (current (ofLaw Q) U) 0 = covariance U U z Q := by
    have hh := (pressure_curvature (ofLaw Q) U z 0).deriv
    rw [tilt_zero,law_ofLaw] at hh
    exact hh
  have hp : 0 < covariance U U z Q := by rwa [← he,hh]
  exact ⟨hp,covariance_limit _ _ _ _,covariance_limit _ _ _ _,
    (covariance_limit _ _ _ _).div (covariance_limit _ _ _ _) hp.ne'⟩

theorem physical_marginal (h : net (R.lists o l) = fun z a => W z a - f)
    (hv : 0 < deriv (current M J) t) :
    ∃ b : ℝ → ℝ, b (current M J t) = 0 ∧
      (∀ᶠ s in 𝓝 0, b (current M J (t+s)) = s) ∧
      (∀ᶠ r in 𝓝 (current M J t), current M J (t + b r) = r ∧
        (maintains M J o t R r (t + b r) ↔ R.Cut ∧
          (∀ k, k ≠ l → balance (M.tilt J t) J o (b r) R k ≤ 0) ∧
          requested M J o t R W (b r) ≤ f)) ∧
      HasDerivAt (requested M J o t R W ∘ b) (unitCost M J o t R W) (current M J t) := by
  obtain ⟨b,hb,hl,hr,hd⟩ :=
    lifted_marginal M _ _ J t (routed_projection _ R o) (R.start o) hv
  refine ⟨b,hb,hl,?_,hd W⟩
  filter_upwards [hr] with r hr'
  have he := single_line M J o t R l W f h (b r)
  rw [hr'] at he
  exact ⟨hr',he⟩

end RenewableSelfRevision.Sensitivity
