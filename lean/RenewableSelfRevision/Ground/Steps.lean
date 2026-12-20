import RenewableSelfRevision.Ground.Cut

noncomputable section
namespace RenewableSelfRevision.Ground
open RenewableSelfRevision.Energy Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] {v : ι → ℝ} {G : Set (ι → ℝ)} {γ : ℝ}
  {f g : Trial G} {x y : Space ι} {d e : ι → Space ι}

def part (z : ι → ℝ) (n : ℕ) := mesh n • z

def walk (z : ι → ℝ) (n k : ℕ) := (k:ℝ) • part z n

omit [Fintype ι] in
theorem walk_last (z : ι → ℝ) (n : ℕ) : walk z n (n+1) = z := by
  rw [walk,part,smul_smul,mesh,Nat.cast_add,Nat.cast_one,mul_one_div,
    div_self (by positivity),one_smul]

omit [Fintype ι] in
theorem walk_next (z : ι → ℝ) (n k : ℕ) :
    walk z n (k+1) = walk z n k + part z n := by
  rw [walk,walk,Nat.cast_add,Nat.cast_one,add_smul,one_smul]

def pathCost (h : Space ι) (z : ι → ℝ) (n : ℕ) (a : ι → ℝ) :=
  ∑ k ∈ Finset.range (n+1), (move (walk z n k) (ahead (part z n) h-h) a)^2

theorem pathCost_nn (h : Space ι) (z : ι → ℝ) (n : ℕ) (a : ι → ℝ) :
    0 ≤ pathCost h z n a := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem pathCost_int (h : Space ι) (z : ι → ℝ) (n : ℕ) : Integrable (pathCost h z n) :=
  integrable_finset_sum _ fun _ _ => (Lp.memLp _).integrable_sq

theorem pathCost_meas (h : Space ι) (z : ι → ℝ) (n : ℕ) : Measurable (pathCost h z n) :=
  Finset.measurable_sum _ fun _ _ => (Lp.stronglyMeasurable _).measurable.pow_const _

theorem pathCost_bound (h : Space ι) {z : ι → ℝ} (hz : 0 ≤ z) (n : ℕ)
    {C : ℝ} (hb : ∀ u, 0 ≤ u → ‖ahead u h-h‖ ≤ ‖u‖*C) :
    (∫ a, pathCost h z n a) ≤ mesh n * (‖z‖*C)^2 := by
  unfold pathCost
  rw [integral_finset_sum _ (fun k _ => (Lp.memLp _).integrable_sq)]
  simp only [← norm_sq,move_norm,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hb (part z n) (smul_nonneg (mesh_pos n).le hz)) 2) (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq ?_
  rw [part,norm_smul,Real.norm_eq_abs,abs_of_pos (mesh_pos n),mesh]
  field_simp

theorem pathCost_zero (h : Space ι) {z : ι → ℝ} (hz : 0 ≤ z)
    {C : ℝ} (hb : ∀ u, 0 ≤ u → ‖ahead u h-h‖ ≤ ‖u‖*C) :
    ∀ᵐ a ∂volume, (⨅ n, pathCost h z n a) = 0 := by
  let F : (ι → ℝ) → ℝ := fun a => ⨅ n, pathCost h z n a
  have hn : 0 ≤ F := fun _ => le_ciInf fun _ => pathCost_nn _ _ _ _
  have he (n : ℕ) (a : ι → ℝ) : F a ≤ pathCost h z n a :=
    ciInf_le ⟨0,forall_mem_range.mpr fun k => pathCost_nn h z k a⟩ n
  have hi : Integrable F :=
    (pathCost_int h z 0).mono' (Measurable.iInf (pathCost_meas h z)).aestronglyMeasurable
      (Eventually.of_forall fun a => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ F a from hn a)]
        exact he 0 a)
  have ht : Tendsto mesh atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply (integral_eq_zero_iff_of_nonneg hn hi).mp
  refine le_antisymm ?_ (integral_nonneg hn)
  have ht' : Tendsto (fun n => mesh n*(‖z‖*C)^2) atTop (𝓝 0) := by
    simpa using ht.mul_const ((‖z‖*C)^2)
  exact ge_of_tendsto ht' (Eventually.of_forall fun n =>
    (integral_mono hi (pathCost_int h z n) (he n)).trans (pathCost_bound h hz n hb))



theorem step_ae {h : Space ι} {W : (ι → ℝ) → ℝ} (hh : ⇑h =ᵐ[volume] W)
    {z : ι → ℝ} (hz : 0 ≤ z) (n k : ℕ) :
    ∀ᵐ a ∂volume, 0 ≤ a →
      move (walk z n k) (ahead (part z n) h-h) a =
        W (a+walk z n (k+1)) - W (a+walk z n k) := by
  let w := walk z n k
  let p := part z n
  have hw : 0 ≤ w := smul_nonneg (Nat.cast_nonneg _) (smul_nonneg (mesh_pos n).le hz)
  filter_upwards [move_ae w (ahead p h-h),ae_add w (Lp.coeFn_sub (ahead p h) h),
    ae_add w (ahead_ae p h),ae_add w hh,ae_add w (ae_add p hh)]
    with a he hs ha he₁ he₂
  intro hq
  rw [he,hs,Pi.sub_apply,ha,if_pos (add_nonneg hq hw),he₂,he₁,walk_next,← add_assoc]

theorem pathCost_small {h : Space ι} {W : (ι → ℝ) → ℝ} (hh : ⇑h =ᵐ[volume] W)
    {z : ι → ℝ} (hz : 0 ≤ z) {C : ℝ} (hb : ∀ u, 0 ≤ u → ‖ahead u h-h‖ ≤ ‖u‖*C) :
    ∀ᵐ a ∂volume, 0 ≤ a → ∀ b : ℝ, 0 < b → ∃ n : ℕ, ∀ k : ℕ, k ≤ n →
         (W (a+walk z n (k+1)) - W (a+walk z n k))^2 < b^2 := by
  have he := ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => step_ae hh hz n k
  filter_upwards [pathCost_zero h hz hb,he] with a ha hd
  intro hq b hpos
  have hs : ∃ n, pathCost h z n a < b^2 := by
    by_contra! h
    exact (sq_pos_of_pos hpos).not_ge ((le_ciInf h).trans_eq ha)
  obtain ⟨n,hn⟩ := hs
  refine ⟨n,fun k hk => ?_⟩
  rw [← hd n k hq]
  exact lt_of_le_of_lt (Finset.single_le_sum (f:=fun k =>
    (move (walk z n k) (ahead (part z n) h-h) a)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ.mpr hk))) hn

end RenewableSelfRevision.Ground
