import RenewableSelfRevision.Perron.Simple
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.Function

/-! Exponential edge tilts and the supporting line for the pressure. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron.Block
open Finset
variable {S A : Type*} [Fintype A] (P : Block S A) (Y : S → A → ℝ)

def tilt (t : ℝ) : Block S A where
  dest := P.dest
  p := fun i a => P.p i a * Real.exp (t * Y i a)
  nn := fun i a => mul_nonneg (P.nn i a) (Real.exp_pos _).le
  live := by
    intro i
    obtain ⟨a,ha⟩ := P.live i
    exact ⟨a,mul_pos ha (Real.exp_pos _)⟩
  reach := by
    intro i j
    simp_rw [mul_pos_iff_of_pos_right (Real.exp_pos _)]
    exact P.reach i j

@[simp] theorem tilt_zero : P.tilt Y 0 = P := by
  cases P
  simp [tilt]

@[simp] theorem tilt_add (s t : ℝ) :
    (P.tilt Y s).tilt Y t = P.tilt Y (s+t) := by
  simp [tilt, add_mul, Real.exp_add, mul_assoc]

theorem tilt_apply (x : S → ℝ) (t : ℝ) (i : S) :
    (P.tilt Y t).op x i = ∑ a, P.p i a * Real.exp (t * Y i a) * x (P.dest i a) := rfl

variable [Fintype S] [Nonempty S]

def pressure (t : ℝ) : ℝ := Real.log (P.tilt Y t).eigen.root

theorem pressure_zero : P.pressure Y 0 = Real.log P.eigen.root := by
  exact congrArg (fun R : Block S A => Real.log R.eigen.root) (P.tilt_zero Y)

theorem pressure_add (s t : ℝ) :
    (P.tilt Y s).pressure Y t = P.pressure Y (s+t) := by
  exact congrArg (fun R : Block S A => Real.log R.eigen.root) (P.tilt_add Y s t)

/-- Row partition function in logarithmic coordinates relative to the Perron law. -/
def logRow (t : ℝ) (u : S → ℝ) (i : S) : ℝ :=
  Real.log (∑ a, P.eigen.law.p i a * Real.exp (t * Y i a + u (P.dest i a)))

theorem logRow_exp (t : ℝ) (u : S → ℝ) (i : S) :
    Real.exp (P.logRow Y t u i) =
      (P.tilt Y t).op (fun j => P.eigen.v j * Real.exp (u j)) i /
        (P.eigen.root * P.eigen.v i) := by
  have hp : 0 < ∑ a, P.eigen.law.p i a * Real.exp (t * Y i a + u (P.dest i a)) := by
    obtain ⟨a,ha⟩ := P.live i
    refine sum_pos' (fun b _ => mul_nonneg (P.eigen.law.nn i b) (Real.exp_pos _).le) ?_
    exact ⟨a,mem_univ _,mul_pos ((P.eigen.q_pos i a).mpr ha) (Real.exp_pos _)⟩
  rw [logRow, Real.exp_log hp, tilt_apply, sum_div]
  refine sum_congr rfl fun a _ => ?_
  change P.eigen.q i a * _ = _
  rw [Eigen.q, Real.exp_add]
  ring

theorem pressure_from_rows (o : S) (t : ℝ) (u : S → ℝ)
    (hu : ∀ i, P.logRow Y t u i = u i + u o) :
    P.pressure Y t = P.pressure Y 0 + u o := by
  let e : (P.tilt Y t).Eigen := {
    root := P.eigen.root * Real.exp (u o)
    v := fun j => P.eigen.v j * Real.exp (u j)
    pos := mul_pos P.eigen.pos (Real.exp_pos _)
    positive := fun j => mul_pos (P.eigen.positive j) (Real.exp_pos _)
    row := by
      intro i
      have h := P.logRow_exp Y t u i
      rw [hu, Real.exp_add] at h
      rw [(div_eq_iff (mul_pos P.eigen.pos (P.eigen.positive i)).ne').mp h.symm]
      ring }
  rw [pressure_zero, pressure, (P.tilt Y t).eigen.root_unique o e]
  exact (Real.log_mul P.eigen.pos.ne' (Real.exp_pos (u o)).ne').trans (by rw [Real.log_exp])

def localMean (o : S) : ℝ := P.eigen.law.mean o (P.eigen.law.row Y)

theorem pressure_tangent_zero (o : S) (t : ℝ) :
    P.pressure Y 0 + t * P.localMean Y o ≤ P.pressure Y t := by
  let Q := P.eigen.law
  let f := (P.tilt Y t).eigen
  let u := fun j => Real.log (f.v j / P.eigen.v j)
  let d := P.pressure Y t - P.pressure Y 0
  have heu (j : S) : Real.exp (u j) = f.v j / P.eigen.v j :=
    Real.exp_log (div_pos (f.positive _) (P.eigen.positive _))
  have he (i : S) : P.logRow Y t u i = u i + d := by
    apply Real.exp_injective
    have hu : (fun j => P.eigen.v j * Real.exp (u j)) = f.v := by
      funext j
      rw [heu, mul_div_cancel₀ _ (P.eigen.positive _).ne']
    rw [logRow_exp, hu, f.row, Real.exp_add, heu]
    have hed : Real.exp d = f.root / P.eigen.root := by
      unfold d
      rw [pressure_zero, pressure, Real.exp_sub, Real.exp_log P.eigen.pos]
      exact congrArg (· / P.eigen.root) (Real.exp_log f.pos)
    rw [hed]
    ring
  have rowBound (i : S) : (t • Q.row Y + Q.avg u) i ≤ (u + fun _ : S => d) i := by
    let a := fun k => t * Y i k + u (P.dest i k)
    have hsum : ∑ k, Q.p i k * Real.exp (a k - (u i + d)) = 1 := by
      simp only [Real.exp_sub, ← mul_div_assoc, ← sum_div]
      exact (div_eq_one_iff_eq (Real.exp_pos _).ne').mpr
        ((Real.exp_log (by
          obtain ⟨k,hk⟩ := P.live i
          refine sum_pos' (fun j _ => mul_nonneg (Q.nn i j) (Real.exp_pos _).le) ?_
          exact ⟨k,mem_univ _,mul_pos ((P.eigen.q_pos i k).mpr hk) (Real.exp_pos _)⟩)).symm.trans
            (congrArg Real.exp (he i)))
    have hh := (sum_le_sum (s := univ) (fun k _ =>
      mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a k - (u i + d))) (Q.nn i k))).trans_eq hsum
    simp only [a,mul_add,mul_sub,mul_one,sum_add_distrib,sum_sub_distrib,
      ← sum_mul,Q.total,one_mul,mul_left_comm (Q.p i _) t,← mul_sum] at hh
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Markov.Law.row, Markov.Law.avg]
    change t * (∑ k, Q.p i k * Y i k) + (∑ k, Q.p i k * u (P.dest i k)) ≤ u i + d
    linarith
  have hmean : Monotone (Q.mean o) := by
    intro x y h
    rw [Q.mean_weight o x,Q.mean_weight o y]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (Q.weight_pos o i).le)
  have h := hmean rowBound
  rw [map_add, map_add, map_smul, smul_eq_mul, Q.invariant, Q.mean_constant] at h
  change P.pressure Y 0 + t * Q.mean o (Q.row Y) ≤ P.pressure Y t
  unfold d at h
  linarith

theorem pressure_tangent (o : S) (s t : ℝ) :
    P.pressure Y s + (t-s) * (P.tilt Y s).localMean Y o ≤ P.pressure Y t := by
  simpa only [pressure_add, add_zero, add_sub_cancel] using
    (P.tilt Y s).pressure_tangent_zero Y o (t-s)

theorem pressure_convex : ConvexOn ℝ Set.univ (P.pressure Y) := by
  obtain ⟨o⟩ := ‹Nonempty S›
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let z := a*x+b*y
  let m := (P.tilt Y z).localMean Y o
  have h := add_le_add (mul_le_mul_of_nonneg_left (P.pressure_tangent Y o z x) ha)
    (mul_le_mul_of_nonneg_left (P.pressure_tangent Y o z y) hb)
  refine le_trans (le_of_eq ?_) h
  change P.pressure Y z = a*(P.pressure Y z+(x-z)*m)+b*(P.pressure Y z+(y-z)*m)
  calc P.pressure Y z = (a+b)*P.pressure Y z + (a*x+b*y - (a+b)*z)*m := by
          rw [hab, one_mul, one_mul, show a*x+b*y = z from rfl, sub_self, zero_mul, add_zero]
       _ = _ := by ring

end RenewableSelfRevision.Perron.Block
