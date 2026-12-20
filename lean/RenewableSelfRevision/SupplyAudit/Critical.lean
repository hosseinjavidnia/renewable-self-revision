import RenewableSelfRevision.SupplyAudit.Strict
import RenewableSelfRevision.SupplyAudit.Envelope

noncomputable section
namespace RenewableSelfRevision.Supply
open Matrix Finset Sparse Filter Topology
open scoped Classical Matrix.Norms.Operator
variable {S T : Type*} [Fintype S] [Fintype T]

theorem solve_at_one {K : Matrix S S ℝ} (hk : NN K) (hr : rho K < 1) (v : S → ℝ) :
    Envelope.residual K 1 ((1-K)⁻¹ *ᵥ v) = v := by
  have hs := Counting.resolvent K (below_one hk hr)
  have he : (1-K)*(1-K)⁻¹ = 1 := by
    refine tendsto_nhds_unique (hs.mul_left (1-K)).tendsto_sum_nat ?_
    have ht := tendsto_const_nhds (x:=(1:Matrix S S ℝ)) |>.sub hs.summable.tendsto_atTop_zero
    rw [sub_zero] at ht
    simpa only [← Finset.mul_sum,mul_neg_geom_sum] using ht
  have hu := congrArg (fun B => B *ᵥ v) he
  dsimp only at hu
  rw [←mulVec_mulVec,Matrix.sub_mulVec,one_mulVec,one_mulVec] at hu
  simpa [Envelope.residual] using hu

theorem at_one {K : Matrix S S ℝ} (hk : NN K) :
    1 ≤ rho K ↔ ∃ v : S → ℝ, 0 ≤ v ∧ (∃ i, 0 < v i) ∧ v ≤ K *ᵥ v := by
  constructor
  · intro h
    obtain ⟨v,hv,hh,he⟩ := minorant hk (one_pos.trans_le h)
    exact ⟨v,hv,hh,le_trans (fun i => le_mul_of_one_le_left (hv i) h) he⟩
  rintro ⟨v,_,hh,he⟩
  exact sub hk hh (by simpa only [one_smul] using he)

namespace Reset
variable (R : Reset S T)

theorem critical_iff (hr : rho R.N < 1) : 1 ≤ rho R.matrix ↔ 1 ≤ rho R.series := by
  rw [at_one R.nn,at_one (R.series_nn hr)]
  have he (v : T → ℝ) : R.series *ᵥ v = R.V *ᵥ ((1-R.N)⁻¹ *ᵥ (R.U *ᵥ v)) := by
    rw [series,←mulVec_mulVec,←mulVec_mulVec]
  constructor
  · rintro ⟨x,hx,hp,hu⟩
    let v := R.V *ᵥ x
    have hv : 0 ≤ v := R.hv.vec hx
    rw [matrix,Matrix.add_mulVec,←mulVec_mulVec] at hu
    have hd : ∃ i, 0 < v i := by
      by_contra! h
      have hz : R.V *ᵥ x = 0 := le_antisymm h hv
      rw [hz,mulVec_zero,add_zero] at hu
      exact hr.not_ge ((at_one R.hn).mpr ⟨x,hx,hp,hu⟩)
    refine ⟨v,hv,hd,?_⟩
    rw [he]
    apply R.hv.compare
    apply Envelope.reflects R.hn hr
    rw [solve_at_one R.hn hr]
    change (1:ℝ) • x - R.N *ᵥ x ≤ R.U *ᵥ v
    rw [one_smul]
    exact sub_le_iff_le_add'.mpr hu
  rintro ⟨v,hv,⟨j,hj⟩,hu⟩
  rw [he] at hu
  let x := (1-R.N)⁻¹ *ᵥ (R.U *ᵥ v)
  have hx : 0 ≤ x := Envelope.reflects R.hn hr (by
    rw [map_zero,solve_at_one R.hn hr]
    exact R.hu.vec hv)
  have hp : ∃ i, 0 < x i := by
    by_contra! h
    have hz : x = 0 := le_antisymm h hx
    change v ≤ R.V *ᵥ x at hu
    rw [hz,mulVec_zero] at hu
    exact hj.not_ge (hu j)
  refine ⟨x,hx,hp,?_⟩
  have ht := solve_at_one R.hn hr (R.U *ᵥ v)
  change (1:ℝ) • x - R.N *ᵥ x = _ at ht
  rw [one_smul] at ht
  rw [matrix,Matrix.add_mulVec,←mulVec_mulVec]
  exact sub_le_iff_le_add'.mp (ht.trans_le (R.hu.compare hu))

theorem converges_iff (hr : rho R.N < 1) :
    rho R.matrix < 1 ↔ rho R.series < 1 := lt_iff_lt_of_le_iff_le (R.critical_iff hr)
end Reset
end RenewableSelfRevision.Supply
