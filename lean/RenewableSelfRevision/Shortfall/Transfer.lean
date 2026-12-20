import RenewableSelfRevision.Shortfall.Words

/-! Scalar nonlinear shortfall. No independent noise in the terminal count is required.
The number of completed words tends to infinity separately at each fixed capacity. -/
noncomputable section
namespace RenewableSelfRevision.Shortfall
open Coefficient Set Filter Topology
open scoped RealInnerProductSpace Classical
open Markov Markov.Law RobinPass MeasureTheory
variable {ℓ a δ B t m c r d μ : ℝ} {G : Set C(Time t,ℝ)}

theorem lower (ht : 0 < t) (hm : m < δ*t) (hc : 0 < c) (hG : IsOpen G)
    (hret : ∀ z : ℝ, 0 ≤ z →
      c * Real.exp (z/2) ≤ ∫ w, G.indicator
        (fun w => Real.exp (z*(w (Wiener.lastTime ht.le)+m))) w ∂(Wiener.window L t))
    (hw : ∀ᶠ B in atTop, ∃ d : ℝ, 0 ≤ d ∧
      ∀ w : List Bool, w.length = horizon t B → Q.scaledPath Y () t B w ∈ G →
      ∀ x : ℝ, 0 ≤ x → x ≤ d → Leak.Safe ℓ a B x w ∧ Leak.finish ℓ B x w ≤ d)
    (hr : t*r < Real.log (c/2)) :
    ∀ᶠ B in atTop, ∀ᶠ n : ℕ in atTop,
      Real.exp (n*(r/B^2)) ≤ Q.probability n () (Leak.test ℓ a B δ ()) := by
  have he := Upper.horizon_tendsto ht
  filter_upwards [finite_blocks ht hc hG hret,hw,(he.const_mul δ).eventually_const_lt hm,
    (he.mul_const r).eventually_lt_const hr,Upper.horizon_positive ht,
    eventually_gt_atTop (0:ℝ)] with B hf hd hu hv hN hB
  obtain ⟨d,hd,hw⟩ := hd
  obtain ⟨μ,hμ,hk⟩ := hf
  have hp : (0:ℝ) < horizon t B := by exact_mod_cast hN
  have hε : 0 < δ/B^2 - m/horizon t B := by
    rw [sub_pos,div_lt_iff₀ hp]
    exact hu.trans_eq (by ring)
  have hr' : (horizon t B:ℝ)*(r/B^2) < Real.log (c/2) :=
    lt_of_eq_of_lt (by ring) hv
  obtain ⟨η,hη,hh⟩ := Lower.cut_parameters (b:=|m| + horizon t B/B) hN hc
    zero_lt_one hε hr'
  filter_upwards [hh,(Lower.count_growth hN).eventually (hk η hη)] with n hn hmass
  exact (hn.2.trans hmass).trans (prefix_lower hd hw hB hN hμ (Nat.succ_pos _)
    (Lower.count_ge hN n) (Lower.count_le _ _) (by simpa using hn.1))

end RenewableSelfRevision.Shortfall
