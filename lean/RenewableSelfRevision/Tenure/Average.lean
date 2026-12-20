import RenewableSelfRevision.Tenure.Green
import RenewableSelfRevision.Predictor.Poisson

/-! Cesàro convergence on a common feeder, including periodic and
reducible transition laws. The elementary splitting uses boundedness
of the stochastic powers and finite rank-nullity. -/
noncomputable section
namespace RenewableSelfRevision.Tenure
open Matrix Sparse Finset Filter Topology
open scoped Classical

structure Feeder (S : Type*) [Fintype S] where
  P : Matrix S S ℝ
  nn : NN P
  total : P *ᵥ 1 = 1

namespace Feeder
variable {S : Type*} [Fintype S] (F : Feeder S)

def gap : (S → ℝ) →ₗ[ℝ] (S → ℝ) := LinearMap.id - F.P.mulVecLin

theorem gaps (v : S → ℝ) : F.gap v = v-F.P *ᵥ v := rfl
theorem harmonic {v : S → ℝ} (hv : v ∈ LinearMap.ker F.gap) :
    F.P *ᵥ v = v := (sub_eq_zero.mp (LinearMap.mem_ker.mp hv)).symm

variable [DecidableEq S]

theorem invariant {h : S → ℝ} (he : F.P *ᵥ h = h) (n : ℕ) :
    (F.P^n) *ᵥ h = h := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',←mulVec_mulVec,ih,he]

theorem bounded (v : S → ℝ) (i : S) (n : ℕ) :
    |((F.P^n) *ᵥ v) i| ≤ ‖v‖ := by
  have hh (j : S) : ‖v j‖ ≤ ‖v‖ := norm_le_pi_norm _ _
  calc
    _ ≤ ∑ j, |(F.P^n) i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (F.P^n) i j * ((1:S → ℝ) j) * ‖v‖ := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul,abs_of_nonneg (pow_nn F.nn n i j),Pi.one_apply,mul_one]
      exact mul_le_mul_of_nonneg_left (hh j) (pow_nn F.nn n i j)
    _ = _ := by
      rw [←sum_mul]
      change ((F.P^n) *ᵥ 1) i * ‖v‖ = _
      rw [F.invariant F.total]; simp

theorem telescope (v : S → ℝ) (i : S) (n : ℕ) :
    ∑ k ∈ Finset.range n, ((F.P^k) *ᵥ F.gap v) i = v i-((F.P^n) *ᵥ v) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,gaps,mulVec_sub,Pi.sub_apply,pow_succ,←mulVec_mulVec]
    ring

def run (f : S → ℝ) (i : S) (n : ℕ) :=
  (∑ k ∈ Finset.range n, ((F.P^k) *ᵥ f) i) / n

theorem gap_limit (v : S → ℝ) (i : S) :
    Tendsto (F.run (F.gap v) i) atTop (𝓝 0) := by
  have ha := tendsto_const_nhds.div_atTop (a:=|v i|+‖v‖) tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm (a:=fun n : ℕ => (|v i|+‖v‖)/(n:ℝ)) ?_ ha
  intro n
  rw [run,telescope,Real.norm_eq_abs,abs_div,show |(n:ℝ)| = n by simp]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add le_rfl (F.bounded v i n))) (Nat.cast_nonneg _)

theorem constant_limit {v : S → ℝ} (hv : F.P *ᵥ v = v) (i : S) :
    Tendsto (F.run v i) atTop (𝓝 (v i)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [run,F.invariant hv]
  field_simp

theorem split (v : S → ℝ) :
    ∃ h w, F.P *ᵥ h = h ∧ F.gap w + h = v := by
  have hd : Disjoint (LinearMap.range F.gap) (LinearMap.ker F.gap) := by
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨w,rfl⟩ hw
    ext i
    exact tendsto_nhds_unique (F.constant_limit (F.harmonic hw) i) (F.gap_limit w i)
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range F.gap) (LinearMap.ker F.gap)
  rw [disjoint_iff.mp hd,finrank_bot,add_zero,LinearMap.finrank_range_add_finrank_ker] at he
  have hm := Submodule.eq_top_of_finrank_eq he
  obtain ⟨_,⟨w,rfl⟩,h,hh,hh'⟩ := Submodule.mem_sup.mp
    (show v ∈ LinearMap.range F.gap ⊔ LinearMap.ker F.gap by rw [hm]; trivial)
  exact ⟨h,w,F.harmonic hh,hh'⟩

theorem cesaro (f : S → ℝ) :
    ∃ h, F.P *ᵥ h = h ∧ ∀ i, Tendsto (F.run f i) atTop (𝓝 (h i)) := by
  obtain ⟨h,w,hh,rfl⟩ := F.split f
  refine ⟨h,hh,fun i => ?_⟩
  have he := (F.gap_limit w i).add (F.constant_limit hh i)
  rw [zero_add] at he
  exact he.congr fun n => by simp [run,mulVec_add,sum_add_distrib,add_div]

end Feeder
end RenewableSelfRevision.Tenure
