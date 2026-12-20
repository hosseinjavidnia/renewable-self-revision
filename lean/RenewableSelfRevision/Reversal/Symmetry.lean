import RenewableSelfRevision.Reversal.Calibration

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Perron Perron.Block
open scoped Classical
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] {M N : Block S A}

/-- A direct bilinear pairing proves equality of the two Perron roots.
Transposition reverses the endpoints, with the diagonal potential on the
target state. Parallel strokes remain separate in the sum. -/
theorem equal_root (r : Match M N) (φ : S → ℝ)
    (h : Balanced r (fun _ _ => 0) φ) :
    M.eigen.root = N.eigen.root := by
  let f (i : S) (a : A) := exp (-φ i)*N.eigen.v i*(M.p i a*M.eigen.v (M.dest i a))
  let g (i : S) (a : A) := exp (-φ i)*M.eigen.v i*(N.p i a*N.eigen.v (N.dest i a))
  have he (i : S) (a : A) : f i a = g (r.rev (i,a)).1 (r.rev (i,a)).2 := by
    by_cases ha : 0 < M.p i a
    · have hb := (r.support i a).mp ha
      have hh := congrArg exp (h i a ha)
      rw [exp_log (div_pos ha hb)] at hh
      simp only [zero_add] at hh
      have hk := (div_eq_iff hb.ne').mp hh
      unfold f g
      rw [r.target i a ha,hk,r.origin i a ha,exp_sub,exp_neg,exp_neg]
      field_simp
    have hz := le_antisymm (le_of_not_gt ha) (M.nn i a)
    have hz' := le_antisymm (le_of_not_gt (mt (r.support i a).mpr ha)) (N.nn _ _)
    simp [f,g,hz,hz']
  let c := ∑ i, exp (-φ i)*N.eigen.v i*M.eigen.v i
  have hc : 0 < c := sum_pos (fun i _ =>
    mul_pos (mul_pos (exp_pos _) (N.eigen.positive i)) (M.eigen.positive i)) univ_nonempty
  have ht := r.sum f g he
  have hm (i : S) : ∑ a, f i a = M.eigen.root * (exp (-φ i)*N.eigen.v i*M.eigen.v i) := by
    rw [show (∑ a, f i a) = exp (-φ i)*N.eigen.v i*M.op M.eigen.v i by
      simp only [f,op_apply,mul_sum],M.eigen.row]
    ring
  have hn (i : S) : ∑ a, g i a = N.eigen.root * (exp (-φ i)*N.eigen.v i*M.eigen.v i) := by
    rw [show (∑ a, g i a) = exp (-φ i)*M.eigen.v i*N.op N.eigen.v i by
      simp only [g,op_apply,mul_sum],N.eigen.row]
    ring
  simp only [hm,hn,←mul_sum] at ht
  exact (mul_left_inj' hc.ne').mp ht

variable {J : S → A → ℝ} {a : ℝ}

structure Reciprocal (M : Block S A) (J : S → A → ℝ) (a : ℝ) extends Match M M where
  φ : S → ℝ
  ratio : Balanced toMatch (fun i x => a*J i x) φ
  odd : ∀ i x, 0 < M.p i x → J (rev (i,x)).1 (rev (i,x)).2 = -J i x

namespace Reciprocal
variable (r : Reciprocal M J a)

omit [Fintype S] [Nonempty S] in
def tilt (t : ℝ) : Match (M.tilt J t) (M.tilt J (-a-t)) where
  rev := r.rev
  support i x := by simp only [Block.tilt,mul_pos_iff_of_pos_right (exp_pos _)]; exact r.support i x
  origin i x h := r.origin _ _ ((mul_pos_iff_of_pos_right (exp_pos _)).mp h)
  target i x h := r.target _ _ ((mul_pos_iff_of_pos_right (exp_pos _)).mp h)

include r in
theorem symmetry (t : ℝ) : M.pressure J t = M.pressure J (-a-t) := by
  apply congrArg log
  refine equal_root (r.tilt t) r.φ ?_
  intro i x h
  have hp := (mul_pos_iff_of_pos_right (exp_pos (t*J i x))).mp h
  have hq := (r.support i x).mp hp
  have he := r.ratio i x hp
  rw [log_div hp.ne' hq.ne'] at he
  simp only [Reciprocal.tilt,Block.tilt,r.odd i x hp]
  rw [log_div (mul_pos hp (exp_pos _)).ne' (mul_pos hq (exp_pos _)).ne',
    log_mul hp.ne' (exp_pos _).ne',log_mul hq.ne' (exp_pos _).ne',log_exp,log_exp]
  linarith

end Reciprocal
end RenewableSelfRevision.Reversal
