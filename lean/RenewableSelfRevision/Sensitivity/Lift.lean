import RenewableSelfRevision.Sensitivity.Marginal
import RenewableSelfRevision.Transport.Labels

/-! Retilting a labelled shadow at a fixed baseline. Payloads on the
lift may store separate workloads for the different carried labels. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real
open scoped Topology
variable {S Z A : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype Z] [Nonempty Z]
    (M : Block S A) (Q : Law Z A) (p : Z → S) (J : S → A → ℝ)

structure Projects : Prop where
  rows : ∀ i a, Q.p i a = M.eigen.law.p (p i) a
  next : ∀ i a, 0 < Q.p i a → p (Q.dest i a) = M.dest (p i) a

def pull (i : Z) := J (p i)
def relative (s : ℝ) (i : Z) := (M.tilt J s).eigen.v (p i) / M.eigen.v (p i)
def newRoot (s : ℝ) := (M.tilt J s).eigen.root / M.eigen.root

omit [Fintype Z] [Nonempty Z] in
theorem scaled_row (h : Projects M Q p) (s : ℝ) (i : Z) (a : A) :
    ((ofLaw Q).tilt (pull p J) s).p i a * relative M p J s (Q.dest i a) =
      newRoot M J s * relative M p J s i * (M.tilt J s).eigen.law.p (p i) a := by
  change Q.p i a * exp (s * J (p i) a) * _ = _ * (M.tilt J s).eigen.q (p i) a
  rcases (Q.nn i a).eq_or_lt with hz|hp
  · have hh : ¬ 0 < M.eigen.q (p i) a := by
      change ¬0 < M.eigen.law.p (p i) a
      rw [← h.rows,← hz]
      exact lt_irrefl _
    rw [M.eigen.q_pos] at hh
    have hh' := le_antisymm (le_of_not_gt hh) (M.nn _ _)
    rw [← hz,Eigen.q]
    simp [tilt,hh']
  · unfold relative
    rw [h.next i a hp,h.rows]
    change M.eigen.q (p i) a * _ * _ = _
    rw [Eigen.q,Eigen.q]
    change _ = _ * (M.p (p i) a * exp (s * J (p i) a) *
      (M.tilt J s).eigen.v (M.dest (p i) a) /
      ((M.tilt J s).eigen.root * (M.tilt J s).eigen.v (p i)))
    unfold newRoot
    have h1 := M.eigen.pos
    have h2 := M.eigen.positive (p i)
    have h3 := M.eigen.positive (M.dest (p i) a)
    have h4 := (M.tilt J s).eigen.pos
    have h5 := (M.tilt J s).eigen.positive (p i)
    field_simp

def liftEigen (h : Projects M Q p) (s : ℝ) : ((ofLaw Q).tilt (pull p J) s).Eigen where
  v := relative M p J s
  root := newRoot M J s
  pos := div_pos (M.tilt J s).eigen.pos M.eigen.pos
  positive := fun _ => div_pos ((M.tilt J s).eigen.positive _) (M.eigen.positive _)
  row := by
    intro i
    change (∑ a, ((ofLaw Q).tilt (pull p J) s).p i a *
      relative M p J s (Q.dest i a)) = _
    simp_rw [scaled_row M Q p J h s i,←mul_sum,(M.tilt J s).eigen.law.total,mul_one]

theorem pull_pressure (h : Projects M Q p) (s : ℝ) :
    (ofLaw Q).pressure (pull p J) s = M.pressure J s - M.pressure J 0 := by
  rw [pressure,((ofLaw Q).tilt (pull p J) s).eigen.root_unique
    (Classical.arbitrary Z) (liftEigen M Q p J h s),pressure_zero,pressure]
  exact log_div (M.tilt J s).eigen.pos.ne' M.eigen.pos.ne'

theorem pull_projection (h : Projects M Q p) (s : ℝ) :
    Projects (M.tilt J s) ((ofLaw Q).tilt (pull p J) s).eigen.law p := by
  let e := liftEigen M Q p J h s
  rw [same_law _ _ e]
  constructor
  · intro i a
    change e.q i a = _
    rw [Eigen.q]
    exact (div_eq_iff (mul_pos e.pos (e.positive i)).ne').mpr
      ((scaled_row M Q p J h s i a).trans (mul_comm _ _))
  · intro i a hp
    apply h.next
    have hh := (e.q_pos i a).mp hp
    exact pos_of_mul_pos_left hh (exp_pos _).le

variable (t : ℝ)

theorem pull_current (h : Projects (M.tilt J t) Q p) (s : ℝ) :
    current (ofLaw Q) (pull p J) s = current M J (t+s) := by
  obtain ⟨i⟩ := ‹Nonempty S›
  have he : (ofLaw Q).pressure (pull p J) = fun v => M.pressure J (t+v) - M.pressure J t := by
    funext v
    rw [pull_pressure _ _ _ _ h,pressure_add,pressure_add,add_zero]
  have h1 := (M.pressure_regular J i (t+s)).2
  have h2 := h1.comp (h := fun a => t+a) s ((hasDerivAt_id' s).const_add t)
  rw [current,he,current,h1.deriv]
  simpa only [Function.comp_def,mul_one] using (h2.sub_const (M.pressure J t)).deriv

theorem pull_curvature (h : Projects (M.tilt J t) Q p) :
    deriv (current (ofLaw Q) (pull p J)) 0 = deriv (current M J) t := by
  obtain ⟨i⟩ := ‹Nonempty S›
  have he : current (ofLaw Q) (pull p J) = fun v => current M J (t+v) :=
    funext (pull_current M Q p J t h)
  have h1 : HasDerivAt (current M J)
      (covariance J J i (M.tilt J t).eigen.law) t := pressure_curvature M J i t
  have ht : HasDerivAt (current M J)
      (covariance J J i (M.tilt J t).eigen.law) (t+0) := by rwa [add_zero]
  have h2 := ht.comp (h := fun a => t+a) 0 ((hasDerivAt_id' (0:ℝ)).const_add t)
  rw [he,h1.deriv]
  simpa only [Function.comp_def,mul_one] using h2.deriv

theorem lifted_marginal (h : Projects (M.tilt J t) Q p) (z : Z)
    (hv : 0 < deriv (current M J) t) :
    ∃ b : ℝ → ℝ, b (current M J t) = 0 ∧
      (∀ᶠ s in 𝓝 0, b (current M J (t+s)) = s) ∧
      (∀ᶠ r in 𝓝 (current M J t), current M J (t + b r) = r) ∧
      ∀ W : Z → A → ℝ,
      HasDerivAt (response (ofLaw Q) (pull p J) W z ∘ b)
        (covariance (pull p J) W z Q / covariance (pull p J) (pull p J) z Q)
        (current M J t) := by
  have hh : 0 < deriv (current (ofLaw Q) (pull p J)) 0 := by
    rwa [pull_curvature M Q p J t h]
  obtain ⟨b,hb,hl,hr,hd⟩ := marginal (ofLaw Q) (pull p J) z 0 hh
  have he := pull_current M Q p J t h
  simp only [he,add_zero] at hb hl hr hd
  refine ⟨b,hb,hl,hr,?_⟩
  intro W
  specialize hd W
  rw [(ofLaw Q).tilt_zero,law_ofLaw] at hd
  exact hd

open Transport
variable {V : Type*} [Fintype V] (R : Routes M.eigen.law V) (o : S)
open scoped Classical

theorem routed_projection : Projects M (R.lifted o) (R.mode o) :=
  ⟨fun _ _ => rfl,fun z a h => R.mode_succ o z a h⟩

end RenewableSelfRevision.Sensitivity
