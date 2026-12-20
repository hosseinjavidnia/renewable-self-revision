import RenewableSelfRevision.Reversal.Calibration

noncomputable section
namespace RenewableSelfRevision.Reversal
open Filter Finset Real Markov Markov.Law Perron Perron.Block
open scoped Classical

variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] {M N : Block S A}
  {W : S → A → ℝ} {θ : ℝ} (C : Calibrated M N θ W) (o : S)

namespace Calibrated

def correction (i : S) :=
  C.potential i + log (N.eigen.law.weight o i) - log (M.eigen.v i) - log (N.eigen.v i)

theorem identity (i : S) (a : A) (ha : 0 < M.p i a) :
    C.toMatch.likelihood o i a = θ⁻¹ * W i a - log (M.eigen.root/N.eigen.root) +
      C.correction o i - C.correction o (M.dest i a) := by
  have hb := (C.support i a).mp ha
  have he := C.ratio i a ha
  rw [log_div ha.ne' hb.ne'] at he
  rw [Match.likelihood,log_div ((M.eigen.q_pos _ _).mpr ha).ne'
    ((C.toMatch.back_pos _ _ _).mpr ha).ne',Match.back]
  rw [log_div (mul_pos (N.eigen.law.weight_pos _ _)
      ((N.eigen.q_pos _ _).mpr hb)).ne' (N.eigen.law.weight_pos _ _).ne',
    log_mul (N.eigen.law.weight_pos _ _).ne' ((N.eigen.q_pos _ _).mpr hb).ne']
  rw [Eigen.q,Eigen.q,log_div (mul_pos ha (M.eigen.positive _)).ne'
      (mul_pos M.eigen.pos (M.eigen.positive _)).ne',
    log_div (mul_pos hb (N.eigen.positive _)).ne' (mul_pos N.eigen.pos (N.eigen.positive _)).ne',
    log_mul ha.ne' (M.eigen.positive _).ne', log_mul hb.ne' (N.eigen.positive _).ne',
    log_mul M.eigen.pos.ne' (M.eigen.positive _).ne',
    log_mul N.eigen.pos.ne' (N.eigen.positive _).ne',log_div M.eigen.pos.ne' N.eigen.pos.ne',
    C.target _ _ ha]
  rw [C.origin _ _ ha] at he ⊢
  simp only [correction]
  simp only [div_eq_inv_mul] at he
  linarith

theorem feed :
    M.localMean W o = θ * (log (M.eigen.root/N.eigen.root) + C.toMatch.KL o) := by
  have he := affine (M := M) (Y := C.toMatch.likelihood o) (Z := W) o
    θ⁻¹ (-log (M.eigen.root/N.eigen.root)) (C.correction o)
    (fun i a h => by rw [C.identity o i a h]; ring)
  rw [Match.KL,he,← div_eq_inv_mul]
  have h := C.positive
  field_simp
  ring

theorem minimum :
    θ * log (M.eigen.root/N.eigen.root) ≤ M.localMean W o ∧
    (θ * log (M.eigen.root/N.eigen.root) = M.localMean W o ↔ M.eigen.q = C.toMatch.back o) := by
  rw [C.feed o, mul_le_mul_iff_right₀ C.positive, mul_right_inj' C.positive.ne',
    le_add_iff_nonneg_right, left_eq_add]
  exact C.toMatch.information o

end Calibrated
end RenewableSelfRevision.Reversal
