import RenewableSelfRevision.Supply.Excursions
import RenewableSelfRevision.Counting.Resolvent
import RenewableSelfRevision.Sparse.Positive

/-! Generating the actual finite first-return law. The local kernels
can be reducible and there is no primitivity hypothesis. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Matrix Finset Sparse Filter Topology
open scoped Classical ENNReal Matrix.Norms.Operator
variable {S T : Type*} [Fintype S] [Fintype T]

theorem below_one {K : Matrix S S ℝ} (hk : NN K) (hr : rho K < 1) :
    spectralRadius ℂ (K.map Complex.ofReal) < 1 := by
  obtain ⟨r,h1,h2⟩ := exists_between hr
  obtain ⟨v,hv,he⟩ := absolute hk h1
  apply lt_of_le_of_lt (b:=ENNReal.ofReal r)
  · rw [spectralRadius]
    refine iSup₂_le fun z hz => ?_
    rw [ENNReal.coe_nnreal_eq]
    exact ENNReal.ofReal_le_ofReal (Sparse.spectrum_bound hk hv he hz)
  exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr h2 |>.trans_eq ENNReal.ofReal_one

namespace Reset
variable (R : Reset S T)
def series := R.V * (1-R.N)⁻¹ * R.U

omit [Fintype T] in
theorem series_sum (hr : rho R.N < 1) :
    HasSum R.first R.series := by
  let f : Matrix S S ℝ →+ Matrix T T ℝ :=
    { toFun := fun K => R.V * K * R.U
      map_zero' := by simp
      map_add' := by intros; simp [Matrix.mul_add,Matrix.add_mul] }
  have hc : Continuous f := by
    change Continuous fun K => R.V * K * R.U
    fun_prop
  exact (Counting.resolvent _ (below_one R.hn hr)).map f hc

omit [Fintype T] in
theorem weighted_series {z : ℝ} (hz : 0 ≤ z) (hr : z*rho R.N < 1) :
    HasSum (fun k : ℕ => z^(k+1) • R.first k)
      (z • (R.V * (1 - z • R.N)⁻¹ * R.U)) := by
  have hh := (R.price z hz).series_sum (by exact (scales R.hn hz).trans_lt hr)
  unfold first at hh
  simpa only [first,price,series,smul_pow,Matrix.mul_smul,Matrix.smul_mul,smul_smul,pow_succ']
    using hh

omit [Fintype T] in
theorem poly_limit (hr : rho R.N < 1) :
    Tendsto R.poly atTop (𝓝 R.series) := by
  have hh := (R.series_sum hr).tendsto_sum_nat
  unfold poly
  simpa only [Reset.sum,Matrix.mul_sum,first,Matrix.mul_assoc] using hh

omit [Fintype T] in
theorem lower_poly (hr : rho R.N < 1) (n : ℕ) (i j : T) : R.poly n i j ≤ R.series i j := by
  apply ge_of_tendsto ((continuous_apply_apply i j).continuousAt.tendsto.comp (R.poly_limit hr))
  filter_upwards [eventually_ge_atTop n] with k hk
  simp only [Function.comp_apply,poly,Reset.sum,Matrix.mul_sum,Matrix.sum_apply]
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun k _ _ =>
    (R.hv.mul ((positive.mul (pow_nn R.hn k)) R.hu)) i j)

omit [Fintype T] in
theorem series_nn (hr : rho R.N < 1) : NN R.series :=
  fun i j => (R.poly_nn 0 i j).trans (R.lower_poly hr 0 i j)
end Reset
end RenewableSelfRevision.Supply
