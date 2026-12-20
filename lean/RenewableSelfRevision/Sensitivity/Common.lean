import RenewableSelfRevision.Sensitivity.Lift
import RenewableSelfRevision.Sensitivity.Ties

/-! Marginal common feed and tied active labels. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real
open scoped Topology Classical
variable {S Z A I : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype Z] [Nonempty Z]
    [Fintype I] [Nonempty I]
    (M : Block S A) (Q : Law Z A) (p : Z → S) (J : S → A → ℝ)
    (t : ℝ) (W : I → Z → A → ℝ) (z : Z)

def feed (b : ℝ → ℝ) (j : I) := response (ofLaw Q) (pull p J) (W j) z ∘ b

def slopeAt (j : I) :=
  covariance (pull p J) (W j) z Q / covariance (pull p J) (pull p J) z Q

omit [Fintype S] [Nonempty S] in
theorem common_feed_iff (b : ℝ → ℝ) (r f : ℝ) :
    (∀ j, ((ofLaw Q).tilt (pull p J) (b r)).localMean (fun i a => W j i a - f) z ≤ 0) ↔
      envelope (feed Q p J W z b) r ≤ f := by
  simp only [feed_iff]
  constructor
  · intro h
    obtain ⟨j,hj⟩ := attained (feed Q p J W z b) r
    rw [← hj]
    exact h j
  · intro h j
    exact (bounded (feed Q p J W z b) j r).trans h

theorem common_selector (h : Projects (M.tilt J t) Q p)
    (hv : 0 < deriv (current M J) t) :
    ∃ b : ℝ → ℝ, b (current M J t) = 0 ∧
      (∀ᶠ r in 𝓝 (current M J t), current M J (t + b r) = r) ∧
      ∃ j k : I, let r := current M J t
                 let f := feed Q p J W z b
                 let d := slopeAt Q p J W z
                 f j r = envelope f r ∧ f k r = envelope f r ∧
                 (∀ i, f i r = envelope f r → d j ≤ d i ∧ d i ≤ d k) ∧
                 HasDerivWithinAt (envelope f) (d j) (Set.Iio r) r ∧
                 HasDerivWithinAt (envelope f) (d k) (Set.Ioi r) r := by
  obtain ⟨b,hb,_,hr,hd⟩ := lifted_marginal M Q p J t h z hv
  let r := current M J t
  let f := feed Q p J W z b
  let d := slopeAt Q p J W z
  let A' := univ.filter (fun j => f j r = envelope f r)
  have hn : A'.Nonempty := by
    obtain ⟨i,hi⟩ := attained f r
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨j,hj,hl⟩ := exists_min_image A' d hn
  obtain ⟨k,hk,hu⟩ := exists_max_image A' d hn
  have hh (i : I) (hi : f i r = envelope f r) : d j ≤ d i ∧ d i ≤ d k := by
    have h' : i ∈ A' := mem_filter.mpr ⟨mem_univ _,hi⟩
    exact ⟨hl i h',hu i h'⟩
  have h1 := (mem_filter.mp hj).2
  have h2 := (mem_filter.mp hk).2
  exact ⟨b,hb,hr,j,k,h1,h2,hh,left_envelope f r d (fun i => hd (W i)) j h1
    (fun i hi => (hh i hi).1),right_envelope f r d (fun i => hd (W i)) k h2
    (fun i hi => (hh i hi).2)⟩

end RenewableSelfRevision.Sensitivity
