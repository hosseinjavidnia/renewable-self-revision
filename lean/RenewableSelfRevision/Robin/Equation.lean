import RenewableSelfRevision.Robin.Continuous

/-! Classical endpoint problem with one-sided derivatives at the ends. -/
noncomputable section
namespace RenewableSelfRevision.Robin
open Filter Real Topology Set

abbrev segment := Icc (0:ℝ) 1

structure Solution (u : ℝ) (f g : ℝ → ℝ) : Prop where
  df : ∀ x ∈ segment, HasDerivWithinAt f (g x) segment x
  dg : ∀ x ∈ segment, HasDerivWithinAt g (-u*f x) segment x

variable {u : ℝ} {f g F G : ℝ → ℝ}

theorem derivative_decreasing (f h : ℝ → ℝ)
    (hd : ∀ x ∈ segment, HasDerivWithinAt f (h x) segment x)
    (hn : ∀ x ∈ segment, h x ≤ 0) : AntitoneOn f segment := by
  have he (x : ℝ) (hx : x ∈ interior segment) : HasDerivAt f (h x) x :=
    (hd x (interior_subset hx)).hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (he x hx).differentiableAt.differentiableWithinAt) ?_
  exact fun x hx => (he x hx).deriv.symm ▸ hn x (interior_subset hx)

theorem Solution.energy (h : Solution u f g) :
    AntitoneOn (fun x => exp (-|1-u| *x)*(f x^2+g x^2)) segment := by
  apply derivative_decreasing _ (fun x => exp (-|1-u| *x)*
    (-(|1-u|)*(f x^2 + g x^2) + 2*(1-u)*f x*g x))
  · intro x hx
    have d := ((((hasDerivAt_id' x).const_mul (-|1-u|)).exp).hasDerivWithinAt
      (s := segment)).mul (((h.df x hx).pow 2).add ((h.dg x hx).pow 2))
    convert d using 1
    simp
    ring
  intro x _
  refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
  rcases le_total 0 (1-u) with he|he
  · rw [abs_of_nonneg he]
    nlinarith [mul_nonneg he (sq_nonneg (f x-g x))]
  rw [abs_of_nonpos he]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg he (sq_nonneg (f x+g x))]

theorem Solution.unique (h : Solution u f g) (hf : f 0 = 0) (hg : g 0 = 0)
    (x : ℝ) (hx : x ∈ segment) : f x = 0 ∧ g x = 0 := by
  have hv := h.energy (show 0 ∈ segment from ⟨le_rfl,zero_le_one⟩) hx hx.1
  simp only [hf,hg,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] at hv
  have h0 := nonpos_of_mul_nonpos_right hv (exp_pos _)
  exact ⟨by nlinarith [sq_nonneg (g x)],by nlinarith [sq_nonneg (f x)]⟩

theorem Solution.difference (h : Solution u f g) (H : Solution u F G) (a : ℝ) :
    Solution u (fun x => f x - a*F x) (fun x => g x - a*G x) := by
  constructor
  · exact fun x hx => (h.df x hx).sub ((H.df x hx).const_mul a)
  intro x hx
  convert (h.dg x hx).sub ((H.dg x hx).const_mul a) using 1
  ring

theorem Solution.wronskian (h : Solution u f g) (H : Solution u F G)
    (x y : ℝ) (hx : x ∈ segment) (hy : y ∈ segment) (he : x ≤ y) :
    f y*G y-g y*F y ≤ f x*G x-g x*F x := by
  refine derivative_decreasing (fun t => f t*G t-g t*F t) (fun _ => 0) ?_
    (fun _ _ => le_rfl) hx hy he
  intro t ht
  convert ((h.df t ht).mul (H.dg t ht)).sub ((h.dg t ht).mul (H.df t ht)) using 1
  ring

end RenewableSelfRevision.Robin
