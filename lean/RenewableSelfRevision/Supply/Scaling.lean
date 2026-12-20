import RenewableSelfRevision.Supply.Diagonal

/-! Scale, compare and test a finite root, without a positivity
assumption on the entire matrix. -/
noncomputable section
namespace RenewableSelfRevision.Supply
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {S T : Type*} [Fintype S] {K : Matrix S S ℝ} {a b : ℝ}

theorem minorant (nn : NN K) (hp : 0 < rho K) :
    ∃ v : S → ℝ, 0 ≤ v ∧ (∃ i, 0 < v i) ∧ rho K • v ≤ K *ᵥ v := by
  obtain ⟨i,_,he⟩ := peak_pos hp
  obtain ⟨v,hv,hh,hl⟩ := subvector_on nn i
  rw [he] at hl
  exact ⟨v,hv,⟨i,hh⟩,hl⟩

theorem absolute (nn : NN K) (hp : rho K < a) :
    ∃ v : S → ℝ, (∀ i, 0 < v i) ∧ K *ᵥ v ≤ a • v := by
  obtain ⟨v,hv,he⟩ := majorant nn hp
  exact ⟨v,hv,fun i => he i (full _ _)⟩

omit [Fintype S] in
theorem scaled (nn : NN K) (ha : 0 ≤ a) : NN (a • K) :=
  fun i j => mul_nonneg ha (nn i j)

theorem scales (nn : NN K) (ha : 0 ≤ a) : rho (a • K) = a * rho K := by
  have hn := scaled nn ha
  apply le_antisymm
  · have ht := (continuousAt_id (x:=rho K)).continuousWithinAt (s:=Set.Ioi (rho K))
    refine ge_of_tendsto (ht.tendsto.const_mul a) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    obtain ⟨v,hv,he⟩ := absolute nn hb
    apply sup hn hv (mul_nonneg ha ((peak_nn _ _).trans (Set.mem_Ioi.mp hb).le))
    rw [smul_mulVec,←smul_smul]
    exact fun i => mul_le_mul_of_nonneg_left (he i) ha
  rcases (peak_nn K 1).eq_or_lt with hz|hh
  · rw [show rho K = 0 from hz.symm,mul_zero]
    exact peak_nn _ _
  obtain ⟨v,_,hp,hl⟩ := minorant nn hh
  apply sub hn hp
  rw [smul_mulVec,←smul_smul]
  exact fun i => mul_le_mul_of_nonneg_left (hl i) ha

theorem vanishing (nn : NN K) (hh : rho K < 1) (v : S → ℝ) (hv : 0 ≤ v)
    (i : S) : Tendsto (fun n : ℕ => ((K^n) *ᵥ v) i) atTop (𝓝 0) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hh
  obtain ⟨w,hw,he⟩ := absolute nn ha
  obtain ⟨c,hc,h⟩ := finite_ratio v hw
  have ha₀ := (peak_nn K 1).trans ha.le
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one ha₀ ha').mul_const (w i)).const_mul c
  rw [zero_mul,mul_zero] at ht
  refine squeeze_zero (fun n => vec_nn (pow_nn nn _) hv i) (fun n => ?_) ht
  refine le_trans (monotone_vec (pow_nn nn n) (show v ≤ c • w from h) i) ?_
  rw [mulVec_smul,Pi.smul_apply,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (super_power nn ha₀ (v:=w)
    (fun j _ => he j) n (full K i)) hc.le

theorem damped [Fintype T] (nn : NN K) (hh : rho K < 1) (v : S → ℝ) (hv : 0 ≤ v)
    (V : Matrix T S ℝ) (j : T) :
    Tendsto (fun n : ℕ => (V *ᵥ ((K^n) *ᵥ v)) j) atTop (𝓝 0) := by
  have h := tendsto_finset_sum univ (fun i _ => (vanishing nn hh v hv i).const_mul (V j i))
  simpa [mulVec,dotProduct] using h

end RenewableSelfRevision.Supply
