import RenewableSelfRevision.Perron.Analytic
import RenewableSelfRevision.Perron.Dual

/-! Derivative of the tilted transition law in a scalar direction. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real
open scoped Topology
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (M : Block S A)
  (J W : S → A → ℝ) (o : S) (Q : Law S A)

def mean := Q.mean o (Q.row J)
def solution := Q.solve o (Q.row J)
def innovation (i : S) (a : A) :=
  J i a + solution J o Q (Q.dest i a) - solution J o Q i - mean J o Q

def covariance := Q.mean o (Q.row (fun i a => innovation J o Q i a * innovation W o Q i a))

omit [Nonempty S] in
theorem innovation_row : Q.row (innovation J o Q) = 0 := by
  funext i
  simp only [row,innovation,smul_eq_mul,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,Q.total,one_mul]
  change Q.row J i + Q.avg (solution J o Q) i - solution J o Q i - mean J o Q = 0
  unfold solution mean
  linarith [Q.poisson o (Q.row J) i]

theorem same_law (e f : M.Eigen) : e.law = f.law := by
  have hr := e.root_unique (Classical.arbitrary S) f
  have hv : M.slack e.root f.v = 0 := by
    rw [hr]
    exact sub_eq_zero.mpr (funext f.row)
  obtain ⟨c,hc⟩ := e.scalar_of_eigen (Classical.arbitrary S) hv
  have hn : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul] at hc
    exact (f.positive (Classical.arbitrary S)).ne' (congrFun hc _)
  have he : e.q = f.q := by
    funext i a
    rw [Eigen.q,Eigen.q,hc,hr,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    have h₁ := f.pos
    have h₂ := e.positive i
    field_simp
  unfold Eigen.law
  congr

theorem normalized_likelihood (s : ℝ) (u : S → ℝ)
    (hu : ∀ i, M.logRow J s u i = u i + u o) (i : S) (a : A) :
    (M.tilt J s).eigen.law.p i a = M.eigen.law.p i a *
      exp (s * J i a + u (M.dest i a) - u i - u o) := by
  let e : (M.tilt J s).Eigen := {
    root := M.eigen.root * exp (u o)
    v := fun j => M.eigen.v j * exp (u j)
    pos := mul_pos M.eigen.pos (exp_pos _)
    positive := fun j => mul_pos (M.eigen.positive j) (exp_pos _)
    row := by
      intro i
      have h := M.logRow_exp J s u i
      rw [hu,exp_add] at h
      rw [(div_eq_iff (mul_pos M.eigen.pos (M.eigen.positive i)).ne').mp h.symm]
      ring }
  rw [same_law _ _ e]
  change (M.p i a * exp (s * J i a) * (M.eigen.v (M.dest i a) * exp (u (M.dest i a)))) /
    (M.eigen.root * exp (u o) * (M.eigen.v i * exp (u i))) = M.eigen.q i a * _
  rw [Eigen.q,exp_sub,exp_sub,exp_add]
  ring

theorem branch :
    ∃ u : ℝ → S → ℝ, u 0 = 0 ∧ HasDerivAt u (solution J o M.eigen.law) 0 ∧
      ∀ᶠ s in 𝓝 0, ∀ i, M.logRow J s (u s) i = u s i + u s o := by
  obtain ⟨e,hd,he⟩ := M.coordinates_equiv J o
  let f := M.coordinates J o
  let g := hd.localInverse f e 0
  let j : ℝ →L[ℝ] (ℝ × (S → ℝ)) := ContinuousLinearMap.inl ℝ ℝ (S → ℝ)
  let p := ContinuousLinearMap.snd ℝ ℝ (S → ℝ)
  have hi : ∀ᶠ z in 𝓝 (f 0), f (g z) = z := hd.eventually_right_inverse
  have dg : HasFDerivAt g (e.symm : _ →L[ℝ] _) (f 0) := hd.to_localInverse.hasFDerivAt
  have hj : j 0 = f 0 := by rw [map_zero]; exact (M.coordinates_zero J o).symm
  have hg : g (f 0) = 0 := hd.localInverse_apply_image
  rw [← hj] at hi dg hg
  refine ⟨p ∘ g ∘ j,by rw [Function.comp_apply,Function.comp_apply,hg,map_zero],?_,?_⟩
  · have dj : HasDerivAt j (1,0) 0 := by convert j.hasFDerivAt.hasDerivAt using 1
    have h := p.hasFDerivAt.comp_hasDerivAt 0 (dg.comp_hasDerivAt 0 dj)
    change HasDerivAt _ (p (e.symm (1,0))) 0 at h
    rw [he] at h
    exact h
  · filter_upwards [j.continuous.continuousAt.eventually hi] with s hs
    have h1 : (g (j s)).1 = s := congrArg Prod.fst hs
    have h2 : (fun i => (g (j s)).2 i + (g (j s)).2 o -
        M.logRow J (g (j s)).1 (g (j s)).2 i) = 0 := congrArg Prod.snd hs
    intro i
    rw [h1] at h2
    exact (sub_eq_zero.mp (congrFun h2 i)).symm

theorem law_derivative (i : S) (a : A) :
    HasDerivAt (fun s => (M.tilt J s).eigen.law.p i a)
      (M.eigen.law.p i a * innovation J o M.eigen.law i a) 0 := by
  obtain ⟨u,h0,hd,hu⟩ := branch M J o
  have d := hasDerivAt_pi.mp hd
  have h := ((((hasDerivAt_id' (0:ℝ)).mul_const (J i a)).add
    (d (M.dest i a))).sub (d i)).sub (d o)
  have hh := h.exp.const_mul (M.eigen.law.p i a)
  simp only [Pi.sub_apply,Pi.add_apply,zero_mul,one_mul,h0,Pi.zero_apply,zero_add,sub_zero,exp_zero] at hh
  exact hh.congr_of_eventuallyEq <| hu.mono fun s hs => normalized_likelihood M J o s (u s) hs i a

end RenewableSelfRevision.Sensitivity
