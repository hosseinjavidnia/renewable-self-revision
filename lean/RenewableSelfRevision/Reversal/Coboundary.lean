import RenewableSelfRevision.Reversal.Calibration
import RenewableSelfRevision.Sensitivity.Covariance

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Filter Topology Markov Markov.Law Perron Perron.Block Sensitivity
open scoped Classical

variable {S A : Type*} [Fintype S] [Fintype A] {Q : Law S A}
  {W J : S → A → ℝ} (o : S) (k b : ℝ) (φ : S → ℝ)

theorem transformed (h : ∀ i a, 0 < Q.p i a →
      W i a = k * J i a + b + φ i - φ (Q.dest i a)) :
    solution W o Q = k • solution J o Q + φ + (fun _ => b - φ o) := by
  let u := solution J o Q
  have he : Q.row W = k • Q.row J + (fun _ => b) + φ - Q.avg φ := by
    funext i
    have hc (z : ℝ) : z = ∑ a, Q.p i a * z := by rw [← sum_mul,Q.total,one_mul]
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,row,avg,mul_sum]
    conv_rhs =>
      arg 1; arg 1; arg 2; rw [hc b]
    conv_rhs =>
      arg 1; arg 2; rw [hc (φ i)]
    rw [← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun a _ => ?_
    by_cases hp : 0 < Q.p i a
    · rw [h _ _ hp]
      ring
    simp [le_antisymm (le_of_not_gt hp) (Q.nn _ _)]
  rw [solution,he,map_sub,map_add,map_add,map_smul]
  apply (Q.anchor_bijective o).injective
  simp only [map_sub,map_add,map_smul,Q.solve_right]
  simp only [solution,Q.solve_right]
  funext i
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,anchor_eq,const_avg]
  ring

theorem affine_law (h : ∀ i a, 0 < Q.p i a →
      W i a = k * J i a + b + φ i - φ (Q.dest i a)) :
    mean W o Q = k*mean J o Q + b ∧
    covariance W W o Q = k^2*covariance J J o Q := by
  have ht := transformed o k b φ h
  have hm : mean W o Q = k*mean J o Q + b := by
    change solution W o Q o = k*solution J o Q o + b
    rw [ht]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨hm,?_⟩
  have hr : Q.row (fun i a => innovation W o Q i a * innovation W o Q i a) =
      k^2 • Q.row (fun i a => innovation J o Q i a * innovation J o Q i a) := by
    funext i
    simp only [row,Pi.smul_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases hp : 0 < Q.p i a
    · have he : innovation W o Q i a = k * innovation J o Q i a := by
        simp only [innovation,h _ _ hp,ht,hm,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      rw [he]
      ring
    simp [le_antisymm (le_of_not_gt hp) (Q.nn _ _)]
  rw [covariance,covariance,hr,map_smul,smul_eq_mul]

theorem measured [Nonempty S] {M : Block S A} (h : ∀ i a, 0 < M.p i a →
      W i a = k * J i a + b + φ i - φ (M.dest i a)) :
    M.localMean W o = k*M.localMean J o + b ∧
    covariance W W o M.eigen.law = k^2*covariance J J o M.eigen.law :=
  affine_law o k b φ (Q := M.eigen.law) (W := W) (J := J)
    (fun i a hp => h _ _ ((M.eigen.q_pos i a).mp hp))

end RenewableSelfRevision.Reversal
