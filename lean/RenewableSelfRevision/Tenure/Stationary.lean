import RenewableSelfRevision.Tenure.Hit

noncomputable section
namespace RenewableSelfRevision.Tenure.Feeder
open Matrix Sparse Finset Filter Topology
open scoped Classical
variable {S : Type*} [Fintype S] [DecidableEq S] (F : Feeder S)

def point (j : S) (k : S) : ℝ := if k = j then 1 else 0
def limit (f : S → ℝ) := (F.cesaro f).choose
def weights (i j : S) := F.limit (point j) i

theorem limit_harmonic (f : S → ℝ) : F.P *ᵥ F.limit f = F.limit f :=
  (F.cesaro f).choose_spec.1

theorem mean (f : S → ℝ) (i : S) : Tendsto (F.run f i) atTop (𝓝 (F.limit f i)) :=
  (F.cesaro f).choose_spec.2 i

theorem representation (f : S → ℝ) (i : S) : F.weights i ⬝ᵥ f = F.limit f i := by
  have hh : Tendsto (fun n => ∑ j, F.run (point j) i n*f j) atTop
      (𝓝 (F.weights i ⬝ᵥ f)) := tendsto_finset_sum _ (fun j _ => (F.mean (point j) i).mul_const _)
  apply tendsto_nhds_unique hh
  apply (F.mean f i).congr
  intro n
  simp only [run,mulVec,dotProduct,div_mul_eq_mul_div,←sum_div,sum_mul,point,mul_ite,
    mul_one,mul_zero,sum_ite_eq']
  rw [sum_comm]
  simp

theorem normalized (i : S) : 0 ≤ F.weights i ∧ ∑ j, F.weights i j = 1 := by
  constructor
  · intro j
    apply ge_of_tendsto (F.mean (point j) i)
    filter_upwards with n
    apply div_nonneg _ (by positivity)
    exact sum_nonneg fun k _ => vec_nn (pow_nn F.nn k)
      (show 0 ≤ point j from fun a => by simp [point]; split <;> norm_num) i
  have hh := tendsto_nhds_unique (F.mean 1 i) (F.constant_limit F.total i)
  simpa [dotProduct] using (F.representation 1 i).trans hh

theorem steady (i : S) : F.weights i ᵥ* F.P = F.weights i := by
  ext j
  have hh : F.weights i ⬝ᵥ F.gap (point j) = 0 := by
    rw [F.representation]
    exact tendsto_nhds_unique (F.mean _ i) (F.gap_limit _ i)
  rw [F.gaps,dotProduct_sub,dotProduct_mulVec,sub_eq_zero] at hh
  simpa [point,dotProduct] using hh.symm

theorem support {i j : S} (hi : F.terminal i) (hj : j ∉ component F.P i) :
    F.weights i j = 0 := by
  have hh (n : ℕ) : (F.P^n) i j = 0 :=
    ((pow_nn F.nn n i j).eq_or_lt.resolve_right fun he =>
      hj ⟨pos_reach F.nn n he,hi _ (pos_reach F.nn n he)⟩).symm
  exact tendsto_nhds_unique (F.mean (point j) i) (tendsto_const_nhds.congr fun n =>
    by simp [point,run,dotProduct,mulVec,hh])

theorem unique_stationary {i : S} (hi : F.terminal i) {μ : S → ℝ}
    (hs : μ ᵥ* F.P = μ) (hr : ∀ j, j ∉ component F.P i → μ j = 0)
    (ht : ∑ j, μ j = 1) : μ = F.weights i := by
  ext j
  obtain ⟨h,w,hh,he⟩ := F.split (point j)
  have he' : h i = F.limit (point j) i := by
    apply tendsto_nhds_unique _ (F.mean (point j) i)
    have hl := (F.gap_limit w i).add (F.constant_limit hh i)
    rw [zero_add] at hl
    exact hl.congr fun n => by rw [←he]; simp [run,mulVec_add,sum_add_distrib,add_div]
  have hu : μ ⬝ᵥ h = h i := by
    calc
      _ = ∑ k, μ k*h i := by
        apply sum_congr rfl
        intro k _
        by_cases hm : k ∈ component F.P i
        · rw [F.same_class hh hi hm.1]
        rw [hr k hm,zero_mul,zero_mul]
      _ = _ := by rw [←sum_mul,ht,one_mul]
  have ha := congrArg (fun v => μ ⬝ᵥ v) he
  dsimp only at ha
  rw [F.gaps,dotProduct_add,dotProduct_sub,dotProduct_mulVec,hs,sub_self,zero_add,hu] at ha
  simpa [point,dotProduct] using (ha.symm.trans he')

theorem pooled {f : S → ℝ} (hf : 0 ≤ f) (hu : f ≤ 1) (i : S) :
    Tendsto (fun n => F.hit (fun j => F.weights j ⬝ᵥ f) n i) atTop (𝓝 (F.limit f i)) := by
  apply F.terminal_hit (F.limit_harmonic f) (fun j _ => (F.representation _ _).symm)
  · exact fun j => sum_nonneg fun k _ => mul_nonneg ((F.normalized j).1 k) (hf k)
  intro j
  refine le_trans ?_ (F.normalized j).2.le
  exact sum_le_sum fun k _ => mul_le_of_le_one_right ((F.normalized j).1 k) (hu k)

end RenewableSelfRevision.Tenure.Feeder
