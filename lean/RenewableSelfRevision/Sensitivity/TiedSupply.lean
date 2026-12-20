import RenewableSelfRevision.Sensitivity.Feed

/-! Common feed on permuted lines, and the affine replenishment example. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real Transport
open scoped Topology Classical
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (M : Block S A) (J : S → A → ℝ) (o : S) (t : ℝ)
    (R : Routes (M.tilt J t).eigen.law V)

theorem tied_supply [Nonempty (R.Label o)] (W : R.Label o → R.Lift o → A → ℝ) (f : ℝ)
    (h : ∀ l, net (R.lists o l) = fun z a => W l z a - f)
    (hv : 0 < deriv (current M J) t) :
    ∃ b : ℝ → ℝ, b (current M J t) = 0 ∧
      (∀ᶠ r in 𝓝 (current M J t), current M J (t + b r) = r ∧
        (maintains M J o t R r (t + b r) ↔ R.Cut ∧
          envelope (fun l => requested M J o t R (W l) ∘ b) r ≤ f)) ∧
      ∃ j k : R.Label o, let r := current M J t
                        let F := fun l => requested M J o t R (W l) ∘ b
                        let d := fun l => unitCost M J o t R (W l)
                        F j r = envelope F r ∧ F k r = envelope F r ∧
                        (∀ i, F i r = envelope F r → d j ≤ d i ∧ d i ≤ d k) ∧
                        HasDerivWithinAt (envelope F) (d j) (Set.Iio r) r ∧
                        HasDerivWithinAt (envelope F) (d k) (Set.Ioi r) r := by
  obtain ⟨b,hb,hr,hd⟩ :=
    common_selector M _ _ J t W (R.start o) (routed_projection _ R o) hv
  refine ⟨b,hb,?_,hd⟩
  filter_upwards [hr] with r hr'
  have he := shifted_window M J o (b r) t R
  rw [hr'] at he
  refine ⟨hr',he.trans (and_congr_right (fun _ => ?_))⟩
  simp only [balance,h,response]
  exact common_feed_iff (R.lifted o) (R.mode o) J W (R.start o) b r f

theorem affine_request (c₀ c₁ a s : ℝ) :
    requested M J o t R (fun z k => c₀ + (c₁-a)*returns M J o t R z k) s =
      c₀ + (c₁-a)*current M J (t+s) := by
  let L := ofLaw (R.lifted o)
  let U := returns M J o t R
  let P := (L.tilt U s).eigen.law
  let z := R.start o
  have he : P.row (fun i k => c₀ + (c₁-a)*U i k) =
      (fun _ => c₀) + (c₁-a) • P.row U := by
    funext i
    simp [row,mul_add,sum_add_distrib,← sum_mul,P.total,mul_left_comm _ (c₁-a),← mul_sum]
  have hc : current L U s = current M J (t+s) :=
    pull_current M _ _ J t (routed_projection _ R o) s
  rw [← hc,current_eq L U z s]
  change P.mean z (P.row _) = c₀ + (c₁-a)*P.mean z (P.row U)
  rw [he,map_add,map_smul,P.mean_constant,smul_eq_mul]

theorem affine_slope (c₀ c₁ a : ℝ) (hv : 0 < deriv (current M J) t) :
    unitCost M J o t R (fun z k => c₀ + (c₁-a)*returns M J o t R z k) = c₁-a := by
  obtain ⟨b,_,_,hr,hd⟩ :=
    lifted_marginal M _ _ J t (routed_projection _ R o) (R.start o) hv
  specialize hd (fun z k => c₀ + (c₁-a)*returns M J o t R z k)
  apply hd.unique
  have ha : HasDerivAt (fun r : ℝ => c₀ + (c₁-a)*r) (c₁-a) (current M J t) := by
    simpa using ((hasDerivAt_id' (current M J t)).const_mul (c₁-a)).const_add c₀
  apply ha.congr_of_eventuallyEq
  filter_upwards [hr] with r hr'
  exact (affine_request M J o t R c₀ c₁ a (b r)).trans (by rw [hr'])

end RenewableSelfRevision.Sensitivity
