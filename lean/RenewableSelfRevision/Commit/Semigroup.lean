import RenewableSelfRevision.Commit.Gate
import RenewableSelfRevision.Predictor.Coins
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Latches RenewableSelfRevision.Predictor NormedSpace
variable {S : Type*} [Fintype S] {D : Gen S}

theorem positive_flow {K : Gen S} (hk : ∀ f : S → ℝ, 0 ≤ f → 0 ≤ K f)
    {f : S → ℝ} (hf : 0 ≤ f) : 0 ≤ exp ℝ K f := by
  intro i
  have hh (n : ℕ) : 0 ≤ (K^n) f := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ',ContinuousLinearMap.mul_apply]
      exact hk _ ih
  let L : Gen S →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (S → ℝ) f)
  have he := (exp_series_hasSum_exp' (𝕂:=ℝ) K).mapL L
  refine hasSum_le ?_ hasSum_zero he
  intro n
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg (by positivity) (hh n i)

theorem shift {c t : ℝ} (hk : ∀ f : S → ℝ, 0 ≤ f → 0 ≤ (D+c • (1:Gen S)) f)
    (ht : 0 ≤ t) {f : S → ℝ} (hf : 0 ≤ f) :
    0 ≤ exp ℝ (t • D) f := by
  have hh : ∀ g : S → ℝ, 0 ≤ g → 0 ≤ (t • (D+c • (1:Gen S))) g := by
    intro g hg i
    exact mul_nonneg ht (hk _ hg i)
  have he := positive_flow hh hf
  rw [smul_add,smul_smul, exp_add_of_commute ((Commute.one_right _).smul_right _),
    ←Algebra.algebraMap_eq_smul_one,←algebraMap_exp_comm,←Real.exp_eq_exp_ℝ,
    Algebra.algebraMap_eq_smul_one,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_smul] at he
  intro i
  exact nonneg_of_mul_nonneg_right (he i) (Real.exp_pos _)

theorem constant (hD : D 1 = 0) (t : ℝ) : exp ℝ (t • D) 1 = 1 := by
  have hh : closed D univ := by
    intro v hv x _
    rw [show v = 0 by ext j; exact hv j trivial, map_zero];rfl
  ext i
  exact solve (Q:=D) (f:=fun _ => 1) (u:=fun _ => 0) hh (mem_univ i)
    (fun s => hasDerivAt_const s _) (fun s j _ => by rw [hD])
    (fun _ _ => rfl) t

def kernel (K : Gen S) (i j : S) := K (fun x => if x = j then 1 else 0) i

theorem averaging (K : Gen S) (i : S) (v : S → ℝ) :
    expectation (kernel K i) v = K v i := by
  let b := fun j x : S => if x = j then (1:ℝ) else 0
  have hh : ∑ j : S, v j • b j = v := by
    ext x; simp [Finset.sum_apply,b]
  have ha := congrArg (fun z => K z i) hh
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at ha
  exact (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans ha

theorem law {c t : ℝ} (hk : ∀ f : S → ℝ, 0 ≤ f → 0 ≤ (D+c • (1:Gen S)) f)
    (hD : D 1 = 0) (ht : 0 ≤ t) (i : S) : Law (kernel (exp ℝ (t • D)) i) := by
  refine ⟨fun j => shift hk ht (f:=fun x => if x=j then 1 else 0) ?_ i,?_⟩
  · intro j; change (0:ℝ) ≤ if _ then _ else _; split <;>norm_num
  have he := averaging (exp ℝ (t • D)) i 1
  simpa [expectation,constant hD] using he

end RenewableSelfRevision.Commit
