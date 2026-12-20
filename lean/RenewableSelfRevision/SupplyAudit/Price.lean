import RenewableSelfRevision.SupplyAudit.Hard
noncomputable section
namespace RenewableSelfRevision.Supply.Inlet
open Matrix Sparse Finset Filter Topology Set
open scoped Classical
variable {S : Type} [Fintype S] [DecidableEq S] {K : Matrix S S ℝ} {ν : S → ℝ}
  {b u q v s : ℝ} {M : ℕ}

variable {a c z : ℝ} {J : Matrix S S ℝ}
def mixed (K : Matrix S S ℝ) (a c : ℝ) := a • (1 : Matrix S S ℝ) + c • K

omit [Fintype S] in
theorem mixed_nn (nn : NN K) (ha : 0 ≤ a) (hc : 0 ≤ c) : NN (mixed K a c) := by
  intro i j
  simp only [mixed,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  exact add_nonneg (mul_nonneg ha (by split <;> simp)) (mul_nonneg hc (nn _ _))

theorem mixed_lower (nn : NN K) (ha : 0 ≤ a) (hc : 0 < c) (hp : 0 < peak K ν) :
    a + c*peak K ν ≤ peak (mixed K a c) ν := by
  obtain ⟨i,⟨j,hj,h⟩,hr⟩ := peak_pos hp
  have hh : reach (mixed K a c) j i := by
    refine Relation.ReflTransGen.mono ?_ h
    intro x y he
    unfold edge mixed
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,Matrix.one_apply]
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha (by split <;> simp)) (mul_pos hc he)
  obtain ⟨w,_,hw,he⟩ := subvector_on nn i
  apply lower (w:=w) (mixed_nn nn ha hc.le) ⟨i,⟨j,hj,hh⟩,hw⟩
  intro l _
  rw [mixed,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,add_mul,mul_assoc,←hr]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (he l) hc.le)

theorem mixed_discount (nn : NN K) (hn : NN J) (hs : NN (K-J)) (ha : 0 ≤ a) (hc : 0 < c)
    (hp : 0 < peak K ν) (hm : ∀ i, ((K-J) *ᵥ 1) i < peak K ν) (hz : z ∈ Ioc (0:ℝ) 1) :
    peak (mixed (reduced K J z) a c) ν < peak (mixed K a c) ν := by
  have he : mixed K a c - c • J = mixed (K-J) a c := by rw [mixed,mixed,smul_sub,add_sub_assoc]
  have hl := mixed_lower nn ha hc hp
  rw [show mixed (reduced K J z) a c = reduced (mixed K a c) (c • J) z from by
    rw [mixed,reduced,reduced,mixed,smul_sub,smul_comm c z,add_sub_assoc]]
  apply strict_discount (J:=c • J) (mixed_nn nn ha hc.le) (fun i j => mul_nonneg hc.le (hn i j))
    (he.symm ▸ mixed_nn hs ha hc.le) hz ((add_pos_of_nonneg_of_pos ha (mul_pos hc hp)).trans_le hl)
  intro i
  rw [he,mixed,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,Pi.one_apply,mul_one]
  exact (add_lt_add_left (mul_lt_mul_of_pos_left (hm i) hc) a).trans_le hl

end RenewableSelfRevision.Supply.Inlet
