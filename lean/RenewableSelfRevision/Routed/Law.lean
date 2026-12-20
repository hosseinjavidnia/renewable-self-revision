import RenewableSelfRevision.Routed.Marked

/-! The two feasibility tests, local successful-operation probabilities,
finite-price normalization, actual routed payment lists and a comparison
region suffice. The coefficient uses all critical lines and all centered
marks, with no full-rank or aperiodicity restriction. -/
noncomputable section
namespace RenewableSelfRevision.Routed
open Markov Markov.Law Coefficient Joint Transport Filter Topology Reserve
open scoped Classical
variable {S A V m : Type*} [Fintype S] [Nonempty S] [Fintype A] [Fintype V] [Fintype m]
    (M : Perron.Block S A) (J : S → A → Vec m) (t : Vec m →L[ℝ] ℝ)
    (R : Routes (law M J t) V) (o : S)
    (check : Observations R o) (test : ℝ → Set (State R o)) (D : Set (State R o))
    {γ : ℝ} {e : ℝ → ℝ}

theorem finite_comparison (hcut : R.Cut) (hmean : ∀ l, load R o l ≤ 0)
    (hg : Geometry D γ) (ht : Approximation R o test D e) :
    Upper.Bounds (physical M (R.mode o)) (event M J t R o check test)
      (basePrice M J t (current M J t o)) (-coefficient M J t R o D) := by
  obtain ⟨K,hK⟩ := max_gauge (m := m)
  have he := Joint.bounds (R.lifted o) (R.start o) (obs M J t R o)
    (signal (CriticalLine R o) m) M (R.mode o) J t (current M J t o)
    (service R o check test) currentSize (surplus R o) (critical R o) (resource m) D
    (obs_lift M J t R o) (obs_center M J t R o) (surplus_mean R o) (fun _ _ _ => rfl)
    hg hK (bracket R o check test D hcut hmean ht)
  rw [coefficient,cost,neg_neg]
  refine ⟨he.nn,?_,?_,?_⟩
  · intro _ _ _ _ h _ w hf
    exact ⟨hf.1,hf.2.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w.length))⟩
  · intro r hr
    unfold Upper.Ordered
    simp_rw [mass_equality]
    exact he.upper r hr
  · intro r hr
    unfold Upper.OrderedLower
    simp_rw [mass_equality]
    exact he.lower r hr

theorem positive_cost (hg : Geometry D γ) (hc : Nonempty (CriticalLine R o)) :
    0 < coefficient M J t R o D := by
  apply neg_pos.mpr
  exact Joint.strict (R.lifted o) (R.start o) (obs M J t R o) (critical R o) (resource m)
    (signal (CriticalLine R o) m) hg (fun _ _ _ => rfl) (actually_circulates R o hc)

theorem routed_inverse_square (hcut : R.Cut) (hmean : ∀ l, load R o l ≤ 0)
    (hg : Geometry D γ) (ht : Approximation R o test D e)
    (hc : Nonempty (CriticalLine R o)) :
    let p := physical M (R.mode o)
    let F := event M J t R o check test
    let j := R.start o
    let b := basePrice M J t (current M J t o)
    let χ := coefficient M J t R o D
    let d := fun B => b - (Upper.gammaSup p F j B).toReal
    0 < χ ∧
    (∀ᶠ B in atTop, Upper.finiteRate (Upper.gammaSup p F j B) ∧
      Upper.finiteRate (Upper.gammaInf p F j B)) ∧
    Tendsto (fun B => B^2*d B) atTop (𝓝 χ) ∧
    Tendsto (fun B => B^2*(b-(Upper.gammaInf p F j B).toReal)) atTop (𝓝 χ) ∧
    (∀ᶠ B in atTop, 0 < d B) ∧
    Tendsto (fun B => d (2*B)/d B) atTop (𝓝 (1/4)) := by
  have h := finite_comparison M J t R o check test D hcut hmean hg ht
  have hs := positive_cost M J t R o D hg hc
  have hh := h.capacity (fun _ => R.start o)
  rw [neg_neg] at hh
  exact ⟨hs,h.finite.mono (fun _ hf => hf _),hh.1,hh.2,
    h.doubling (neg_neg_of_pos hs) (fun _ => R.start o)⟩

end RenewableSelfRevision.Routed
