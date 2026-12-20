import RenewableSelfRevision.Sensitivity.Innovation

/-! Differentiated stationary responses via the Poisson equation. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real
open scoped Topology
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (M : Block S A)
  (J W : S → A → ℝ) (o : S) (Q : Law S A)

omit [Nonempty S] in
theorem mean_shift (T : Law S A) (f : S → ℝ) :
    T.mean o f = Q.mean o f + T.mean o (T.avg (Q.solve o f) - Q.avg (Q.solve o f)) := by
  let u := Q.solve o f
  have he : f = (fun _ => Q.mean o f) + u - Q.avg u := by
    funext j
    simp only [Pi.sub_apply,Pi.add_apply]
    unfold u
    linarith [Q.poisson o f j]
  have h := congrArg (T.mean o) he
  rw [map_sub,map_add,T.mean_constant] at h
  rw [map_sub,T.invariant]
  unfold u at h
  linarith

omit [Nonempty S] in
theorem edge_shift (T : Law S A) (hd : Q.dest = T.dest) :
    mean W o T = mean W o Q + T.mean o (T.row (innovation W o Q)) := by
  let u := solution W o Q
  have he : T.row (innovation W o Q) = T.row W + T.avg u - u - (fun _ => mean W o Q) := by
    funext i
    simp only [row,innovation,smul_eq_mul,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,
      ← sum_mul,T.total,one_mul,hd,Pi.add_apply,Pi.sub_apply]
    rfl
  rw [he,map_sub,map_sub,map_add,T.invariant,T.mean_constant]
  change T.mean o (T.row W) = _
  ring

theorem mean_continuous (f : S → ℝ) :
    Tendsto (fun s => (M.tilt J s).eigen.law.mean o f) (𝓝 0) (𝓝 (M.eigen.law.mean o f)) := by
  let T (s) := (M.tilt J s).eigen.law
  let U := M.eigen.law
  let v := U.solve o f
  let g (i : S) (s : ℝ) := T s |>.avg v i
  have hg (i : S) : Tendsto (g i) (𝓝 0) (𝓝 (U.avg v i)) := by
    unfold g
    simp only [avg]
    apply tendsto_finset_sum
    intro a _
    have ht := (law_derivative M J o i a).continuousAt.tendsto
    rw [M.tilt_zero] at ht
    exact ht.mul_const _
  have small (i : S) : Tendsto (fun s => (T s).weight o i * (g i s - U.avg v i)) (𝓝 0) (𝓝 0) := by
    have hh := (hg i).sub_const (U.avg v i)
    rw [sub_self] at hh
    have hn := hh.norm
    rw [norm_zero] at hn
    apply squeeze_zero_norm' _ hn
    exact Eventually.of_forall fun s => by
      rw [norm_mul,Real.norm_eq_abs ((T s).weight _ _),abs_of_pos ((T s).weight_pos o i)]
      have hw := (single_le_sum (fun j _ => ((T s).weight_pos o j).le) (mem_univ i)).trans_eq
        ((T s).weight_sum o)
      exact mul_le_of_le_one_left (norm_nonneg _) hw
  have h := (tendsto_finset_sum univ (fun i _ => small i)).const_add (U.mean o f)
  rw [sum_const_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun s => ?_)
  change _ = (T s).mean o f
  rw [mean_shift o U (T s) f,(T s).mean_weight o (_ - _)]
  rfl

theorem weight_continuous (i : S) :
    Tendsto (fun s => (M.tilt J s).eigen.law.weight o i) (𝓝 0)
      (𝓝 (M.eigen.law.weight o i)) := mean_continuous M J o (point i)

theorem product_zero {f g : ℝ → ℝ} {a : ℝ} (hf : Tendsto f (𝓝 0) (𝓝 (f 0)))
    (hg : HasDerivAt g a 0) (h0 : g 0 = 0) :
    HasDerivAt (fun s => f s * g s) (f 0 * a) 0 := by
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field] at hg ⊢
  simp only [h0,mul_zero,sub_zero,mul_div_assoc]
  simp only [h0,sub_zero] at hg
  exact (hf.mono_left nhdsWithin_le_nhds).mul hg

theorem response_derivative_zero :
    HasDerivAt (fun s => (M.tilt J s).localMean W o)
      (covariance J W o M.eigen.law) 0 := by
  let T (s) := (M.tilt J s).eigen.law
  let U := M.eigen.law
  let D := innovation W o U
  let G (i : S) (s : ℝ) := (T s).row D i
  let C := U.row (fun i a => innovation J o U i a * D i a)
  have he (s : ℝ) : (M.tilt J s).localMean W o =
      mean W o U + ∑ i, (T s).weight o i * G i s := by
    change mean W o (T s) = _
    rw [edge_shift W o U (T s) rfl,(T s).mean_weight]
  have h0 : T 0 = U := by unfold T U; rw [M.tilt_zero]
  have hd (i : S) : HasDerivAt (G i) (C i) 0 := by
    have hh := HasDerivAt.fun_sum (u := univ) (fun a _ =>
      (law_derivative M J o i a).mul_const (D i a))
    simpa only [G,T,C,U,row,smul_eq_mul,mul_assoc] using hh
  have hh (i : S) (_ : i ∈ univ) :
      HasDerivAt (fun s => (T s).weight o i * G i s) (U.weight o i * C i) 0 := by
    have hi : Tendsto (fun s => (T s).weight o i) (𝓝 0) (𝓝 ((T 0).weight o i)) := by
      rw [h0]
      exact weight_continuous M J o i
    have hz : G i 0 = 0 := by
      unfold G D
      rw [h0,innovation_row]
      rfl
    have h := product_zero hi (hd i) hz
    rw [h0] at h
    exact h
  have hcov : covariance J W o U = ∑ i, U.weight o i * C i := U.mean_weight o C
  rw [hcov]
  exact ((HasDerivAt.fun_sum hh).const_add _).congr_of_eventuallyEq (Eventually.of_forall he)

theorem response_derivative (t : ℝ) :
    HasDerivAt (fun s => (M.tilt J s).localMean W o)
      (covariance J W o (M.tilt J t).eigen.law) t := by
  have hd := response_derivative_zero (M.tilt J t) J W o
  have h : HasDerivAt (fun x => x-t) 1 t := (hasDerivAt_id' t).sub_const t
  rw [← sub_self t] at hd
  have he := hd.comp (h := fun s => s-t) t h
  rw [mul_one] at he
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [tilt_add])

theorem pressure_curvature (t : ℝ) :
    HasDerivAt (deriv (M.pressure J)) (covariance J J o (M.tilt J t).eigen.law) t := by
  have hh : deriv (M.pressure J) = fun s => (M.tilt J s).localMean J o :=
    funext fun s => (M.pressure_regular J o s).2.deriv
  rw [hh]
  exact response_derivative M J J o t

end RenewableSelfRevision.Sensitivity
