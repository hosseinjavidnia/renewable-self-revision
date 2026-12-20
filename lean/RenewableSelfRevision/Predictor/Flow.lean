import RenewableSelfRevision.Predictor.Hidden
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
namespace RenewableSelfRevision.Predictor
open Filter Topology Set Real Finset
open scoped Classical Matrix Matrix.Norms.Operator NNReal
variable {S : Type*} [Fintype S] {Q P R : Matrix S S ℝ} {a b t : ℝ}

theorem unique_flow (ht : 0 ≤ t) (f : ℝ → Matrix S S ℝ) (h0 : f 0 = 1)
    (hf : ∀ s ∈ Icc 0 t, HasDerivWithinAt f (f s * Q) (Icc 0 t) s) :
    f t = flow Q t := by
  rcases ht.eq_or_lt with h | h
  · rw [←h,h0,flow_zero]
  let g := f * (flow Q ∘ (fun s => t-s))
  have hg (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivWithinAt g 0 (Icc 0 t) s := by
    have hh := (backward Q (t-s)).scomp (h:=fun x => t-x) s
      ((hasDerivAt_id' s).const_sub t)
    have hm := (hf s hs).mul hh.hasDerivWithinAt
    simpa [g,mul_assoc] using hm
  have he := (convex_Icc 0 t).norm_image_sub_le_of_norm_derivWithin_le
    (fun s hs => (hg s hs).differentiableWithinAt)
    (C:=0) (fun s hs => by rw [(hg s hs).derivWithin (uniqueDiffOn_Icc h s hs),norm_zero])
    (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  simpa [g,h0,flow_zero,sub_eq_zero] using he

theorem continuous_vec {X : Type*} [TopologicalSpace X] {ν : X → S → ℝ}
    {K : X → Matrix S S ℝ} (hn : Continuous ν) (hk : Continuous K) (j : S) :
    Continuous (fun x => (ν x ᵥ* K x) j) :=
  continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp hn).mul (hk.matrix_elem i j)

theorem continuous_alive {X : Type*} [TopologicalSpace X] {ν : X → S → ℝ}
    {K : X → Matrix S S ℝ} (hn : Continuous ν) (hk : Continuous K) :
    Continuous (fun x => alive (ν x) (K x)) :=
  continuous_finset_sum _ fun j _ => continuous_vec hn hk j

theorem continuous_posterior {X : Type*} [TopologicalSpace X] {ν : X → S → ℝ}
    {K : X → Matrix S S ℝ} (hn : Continuous ν) (hk : Continuous K) {x : X}
    (h : 0 < alive (ν x) (K x)) : ContinuousAt (fun z => posterior (ν z) (K z)) x :=
  continuousAt_pi.mpr fun j =>
    (continuous_vec hn hk j).continuousAt.div (continuous_alive hn hk).continuousAt h.ne'

theorem finite_error {ν η : S → ℝ} (hn : Law ν) (he : Law η) (h : Killed Q)
    (h' : Killed R) (ht : 0 ≤ t) (ha : 0 < a) (hb : ∀ i, -R i i ≤ a) (N : ℕ) :
    |alive ν (flow Q t) - alive η (truncated R a t N)| ≤
      tv ν η + t*‖Q-R‖ + tail (a*t) N := by
  rw [alive_eq,alive_eq]
  have hf : ∀ i : S, (1 : S → ℝ) i ∈ Icc (0:ℝ) 1 := fun _ => ⟨zero_le_one,le_rfl⟩
  exact (abs_sub_le _ (payoff η (flow R t) 1) _).trans
    (add_le_add ((drift hn he h h' ht hf).trans (min_le_right ..))
      ((payoff_norm he hf).trans (truncation h' ha hb ht N)))


def hybrid (Q M R : Matrix S S ℝ) (t s : ℝ) := flow Q s * M * flow R (t-s)

theorem hybrid_deriv (Q M R : Matrix S S ℝ) (t s : ℝ) :
    HasDerivAt (hybrid Q M R t) (flow Q s * (Q*M-M*R) * flow R (t-s)) s := by
  have hh := (backward R (t-s)).scomp (h:=fun x => t-x) s
    ((hasDerivAt_id' s).const_sub t)
  have he := ((forward Q s).mul_const M).mul hh
  unfold hybrid
  simpa [Function.comp_def,Pi.mul_def,mul_add,add_mul,mul_assoc,sub_eq_add_neg] using he

theorem hybrid_grid (hq : Killed Q) (hr : Killed R)
    (ha : a ∈ Icc 0 t) (hb : b ∈ Icc 0 t) :
    ‖hybrid Q P R t b - hybrid Q P R t a‖ ≤ ‖Q*P-P*R‖ * |b-a| := by
  rw [←Real.norm_eq_abs]
  refine (convex_Icc 0 t).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hybrid_deriv Q P R t s).differentiableAt) ?_ ha hb
  intro s hs
  rw [(hybrid_deriv Q P R t s).deriv]
  refine (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (hr.subkernel (sub_nonneg.mpr hs.2)).norm).trans ?_)
  exact (norm_mul_le ..).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hq.subkernel hs.1).norm)

end RenewableSelfRevision.Predictor

