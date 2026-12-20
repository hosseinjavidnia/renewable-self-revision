import RenewableSelfRevision.Supply.ResetBlock

/-! A finite truncation suffices whenever both inequalities are
strict. The proof uses a nonnegative subvector on a maximal class.
No invertibility hypothesis on the reset block is needed. -/
noncomputable section
namespace RenewableSelfRevision.Supply.Reset
open Finset Matrix Relation Sparse Filter Topology
open scoped Classical
variable {S T : Type*} [Fintype S] [Fintype T] (R : Reset S T)
  {v : S → ℝ} {a : ℝ}

omit [Fintype T] in
theorem packet_mono (n : ℕ) (i : S) (j : T) : R.packet n i j ≤ R.packet (n+1) i j := by
  rw [R.sum n,R.sum (n+1),sum_range_succ,Matrix.add_apply]
  exact le_add_of_nonneg_right ((positive.mul (pow_nn R.hn _) R.hu) i j)

theorem unwind (hv : 0 ≤ v) (ha : 1 ≤ a) (he : a • v ≤ R.matrix *ᵥ v) (n : ℕ) :
    a • v ≤ ((R.N^(n+1)) *ᵥ v) + R.packet (n+1) *ᵥ (R.V *ᵥ v) := by
  induction n with
  | zero =>
    rw [matrix,Matrix.add_mulVec,←mulVec_mulVec] at he
    simpa [packet] using he
  | succ n ih =>
    have hh : v ≤ a • v := fun i => le_mul_of_one_le_left (hv i) ha
    have hu := R.hn.compare (hh.trans ih)
    rw [matrix,Matrix.add_mulVec,←mulVec_mulVec] at he
    rw [mulVec_add,mulVec_mulVec,mulVec_mulVec,←pow_succ'] at hu
    rw [packet,Matrix.add_mulVec]
    intro i
    have h := he i
    have h' := hu i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h h' ⊢
    linarith

theorem inserted (hn : rho R.N < 1) (ha : 1 < a) (hp : ∃ i, 0 < v i)
    (he : a • v ≤ R.matrix *ᵥ v) : R.V *ᵥ v ≠ 0 := by
  intro hz
  rw [matrix,Matrix.add_mulVec,←mulVec_mulVec,hz,mulVec_zero,add_zero] at he
  exact (hn.trans ha).not_ge (sub R.hn hp he)

theorem above (hn : rho R.N < 1) (hp : 1 < rho R.matrix) :
    ∃ n, 1 < rho (R.poly n) := by
  obtain ⟨v,hv,hh,he⟩ := minorant R.nn (zero_lt_one.trans hp)
  let w := R.V *ᵥ v
  have hw : 0 ≤ w := R.hv.vec hv
  have hpos : ∃ i, 0 < w i := by
    by_contra! h
    exact R.inserted hn hp hh he (le_antisymm h hw)
  obtain ⟨a,ha,ha'⟩ := exists_between hp
  have hlim (i : T) : ∀ᶠ n in atTop, a*w i ≤ (R.poly (n+1) *ᵥ w) i := by
    rcases (show 0 ≤ w i from hw i).eq_or_lt with hz|hh
    · exact Eventually.of_forall fun n => by rw [←hz,mul_zero]; exact vec_nn (R.poly_nn _) hw _
    have ht := (damped R.hn hn v hv R.V i).comp (tendsto_add_atTop_nat 1)
    have hε := mul_pos (sub_pos.mpr ha') hh
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hl
    have hu := R.hv.compare (R.unwind hv hp.le he n) i
    rw [mulVec_add,mulVec_smul,Pi.smul_apply,smul_eq_mul,
      Pi.add_apply] at hu
    dsimp only [poly,w,Function.comp_apply] at hl ⊢
    rw [←mulVec_mulVec]
    linarith
  obtain ⟨n,h⟩ := (eventually_all.mpr hlim).exists
  exact ⟨n+1,ha.trans_le (sub (R.poly_nn _) hpos h)⟩

theorem below {n : ℕ} (hp : 1 < rho (R.poly n)) : 1 ≤ rho R.matrix := by
  obtain ⟨w,hw,⟨j,hj⟩,he⟩ := minorant (R.poly_nn n) (zero_lt_one.trans hp)
  let y := R.packet n *ᵥ w
  have hy : 0 ≤ y := (R.packet_nn n).vec hw
  have hh : w ≤ R.V *ᵥ y := by
    rw [poly,←mulVec_mulVec] at he
    exact le_trans (show w ≤ rho (R.V * R.packet n) • w from
      fun i => le_mul_of_one_le_left (hw i) hp.le) he
  have hl : ∃ i, 0 < y i := by
    by_contra! h
    rw [show y = 0 from le_antisymm h hy,mulVec_zero] at hh
    exact hj.not_ge (hh _)
  apply sub R.nn hl
  have hle : y ≤ R.packet (n+1) *ᵥ w :=
    fun i => sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (R.packet_mono n i k) (hw k)
  rw [packet,Matrix.add_mulVec,←mulVec_mulVec,add_comm] at hle
  rw [one_smul,matrix,Matrix.add_mulVec,←mulVec_mulVec]
  exact hle.trans (add_le_add le_rfl (R.hu.compare hh))

end RenewableSelfRevision.Supply.Reset
