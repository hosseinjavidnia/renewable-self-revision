import RenewableSelfRevision.Reversal.Information

noncomputable section
namespace RenewableSelfRevision.Reversal
open Filter Finset Real Markov Markov.Law Perron Perron.Block
open scoped Classical

variable {S A : Type*} [Fintype A] {M N : Block S A}

def Balanced (r : Match M N) (Y : S → A → ℝ) (φ : S → ℝ) :=
  ∀ i a, 0 < M.p i a →
    log (M.p i a / N.p (r.rev (i,a)).1 (r.rev (i,a)).2) = Y i a + φ i - φ (M.dest i a)

structure Calibrated (M N : Block S A) (θ : ℝ) (W : S → A → ℝ) extends Match M N where
  positive : 0 < θ
  potential : S → ℝ
  ratio : Balanced toMatch (fun i a => W i a / θ) potential

variable [Fintype S] [Nonempty S] (o : S)

theorem affine {Y Z : S → A → ℝ} (k b : ℝ) (φ : S → ℝ)
    (h : ∀ i a, 0 < M.p i a → Y i a = k*Z i a + b + φ i - φ (M.dest i a)) :
    M.localMean Y o = k*M.localMean Z o + b := by
  let Q := M.eigen.law
  have he : Q.row Y = k • Q.row Z + (fun _ => b) + φ - Q.avg φ := by
    funext i
    have hc (z : ℝ) : z = ∑ a, Q.p i a * z := by rw [← sum_mul,Q.total,one_mul]
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,row,avg,mul_sum]
    conv_rhs =>
      arg 1; arg 1; arg 2; rw [hc b]
    conv_rhs =>
      arg 1; arg 2; rw [hc (φ i)]
    rw [← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases hp : 0 < M.p i a
    · have hq : Q.dest i a = M.dest i a := rfl
      rw [h i a hp,hq]
      ring
    have hz : Q.p i a = 0 := le_antisymm
      (le_of_not_gt (mt (M.eigen.q_pos i a).mp hp)) (Q.nn i a)
    simp [hz]
  change Q.mean o (Q.row Y) = _
  rw [he,map_sub,map_add,map_add,map_smul,smul_eq_mul,Q.invariant,Q.mean_constant,
    add_sub_cancel_right]
  rfl

namespace Match
variable (r : Match M N)

def likelihood (i : S) (a : A) := log (M.eigen.q i a/r.back o i a)
def KL := M.localMean (r.likelihood o) o

theorem row_gap (i : S) :
    0 ≤ M.eigen.law.row (r.likelihood o) i ∧
      (M.eigen.law.row (r.likelihood o) i = 0 ↔ M.eigen.q i = r.back o i) :=
  gap (M.eigen.q_nonneg i) (r.back_nn o i)
    (fun a => (M.eigen.q_pos i a).trans (r.back_pos o i a).symm)
    ((M.eigen.q_total i).trans (r.back_total o i).symm)

theorem information : 0 ≤ r.KL o ∧ (r.KL o = 0 ↔ M.eigen.q = r.back o) := by
  have hn := fun i => (r.row_gap o i).1
  constructor
  · rw [KL,localMean,mean_weight]
    exact sum_nonneg fun i _ => mul_nonneg (M.eigen.law.weight_pos _ _).le (hn _)
  constructor
  · intro h
    funext i
    apply (r.row_gap o i).2.mp
    exact le_antisymm (le_of_not_gt fun hi =>
      (M.eigen.law.mean_strict o hn i hi).ne' h) (hn i)
  intro h
  have hz : M.eigen.law.row (r.likelihood o) = 0 :=
    funext fun i => (r.row_gap o i).2.mpr (congrFun h i)
  rw [KL,localMean,hz,map_zero]

end Match
end RenewableSelfRevision.Reversal
