import RenewableSelfRevision.Kinetic.Duhamel

noncomputable section
namespace RenewableSelfRevision.Kinetic
open Predictor Set Real Finset Filter MeasureTheory intervalIntegral
open scoped Classical Matrix Matrix.Norms.Operator NNReal Topology

variable {S : Type*} [Fintype S] {a b c t : ℝ} {Q : ℝ → Mat S}
    (hab : a ≤ b) (h : Bounded Q c)

theorem split (ht : t ∈ Icc a b) : run hab h = run ht.1 h * run ht.2 h := by
  let L := solution true hab h
  let V := solution false ht.2 h
  let p (u) := L u * Q u
  let q (u) := Q u * V u
  have hp (x y) : IntervalIntegrable p volume x y :=
    (h.integrable x y).continuousOn_mul L.continuous.continuousOn
  have hq : IntervalIntegrable q volume t b :=
    (h.integrable _ _).mul_continuousOn V.continuous.continuousOn
  have hs (u) (hu : u ∈ Icc t b) : L u - (L t - 1) = 1 + ∫ x in t..u, p x := by
    have hu' : L u = 1 + ∫ x in a..u, p x := forward hab h ⟨ht.1.trans hu.1,hu.2⟩
    have ht' : L t = 1 + ∫ x in a..t, p x := forward hab h ht
    rw [hu',ht',←integral_add_adjacent_intervals (hp a t) (hp t u)]
    abel
  have hr (u) (hu : u ∈ Icc t b) : V u = 1 + ∫ x in u..b, q x := backward ht.2 h hu
  have he := cancel ht.2 (hp _ _) hq hs hr
  have hv (u) : p u * V u - (L u - (L t - 1)) * q u = (L t - 1) * q u := by
    rw [sub_mul]
    simp only [p,q,mul_assoc]
    abel
  have hm : (∫ u in t..b, (L t - 1) * q u) = (L t - 1) * (∫ u in t..b, q u) :=
    ((ContinuousLinearMap.mul ℝ (Mat S)) (L t - 1)).intervalIntegral_comp_comm hq
  simp_rw [hv] at he
  rw [hm,eq_sub_iff_add_eq'.mpr (hr t ⟨le_rfl,ht.2⟩).symm,sub_mul,mul_sub,one_mul,mul_one] at he
  rw [←front hab h ht,equal ht.2 h]
  change L b = L t * V t
  exact sub_eq_zero.mp (by
    have ha := sub_eq_zero.mpr he
    linear_combination (norm := abel) ha)

theorem instant : run (a:=a) le_rfl h = 1 := left _ _

theorem product_cost {A B C D : Mat S} (ha : Stochastic A) (hd : Stochastic D) :
    ‖A*B-C*D‖ ≤ ‖A-C‖ + ‖B-D‖ := by
  rw [show A*B-C*D=(A-C)*D+A*(B-D) by rw [sub_mul,mul_sub];abel]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) hd.subkernel.norm))
    ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) ha.subkernel.norm)))

end RenewableSelfRevision.Kinetic
