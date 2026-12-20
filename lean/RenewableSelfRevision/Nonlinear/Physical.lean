import RenewableSelfRevision.Nonlinear.Local
import RenewableSelfRevision.Markov.Uniform

/-! On the physical clock the uncorrected usage path tracks the
corrected path uniformly over all words and all starting modes. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Markov Markov.Law Set Real Filter Topology
open scoped NNReal Classical
variable {κ S A E : Type*} [Fintype κ] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  (i : S) {T B K U : ℝ} (hT : 0 ≤ T) (u : List A) {j : ℕ}

def clock (hT : 0 ≤ T) (B : ℝ) (j : ℕ) : Wiener.Time T :=
  projIcc 0 T hT (j/B^2)

def readUse (i : S) (B : ℝ) (u : List A) (j : ℕ) :=
  B⁻¹ • X (Q.partialSum Y i u j)

theorem clock_eq (hB : 0 < B) (hj : j ≤ horizon T B) :
    (clock hT B j).val = (j:ℝ)/B^2 := by
  have he : (j:ℝ) ≤ B^2*T := (Nat.cast_le.mpr hj).trans (Nat.floor_le (by positivity))
  have h : (j:ℝ)/B^2 ∈ Icc 0 T := ⟨by positivity,(div_le_iff₀ (by positivity)).mpr
    (by linarith)⟩
  rw [clock,projIcc_of_mem _ h]

theorem clock_step (hB : 0 < B) (hj : j < horizon T B) :
    stepSize (clock hT B) j = 1/B^2 := by
  rw [stepSize,clock_eq hT hB hj,clock_eq hT hB hj.le,Nat.cast_succ]
  ring

theorem clock_last (hB : 0 < B) :
    T-(clock hT B (horizon T B)).val ≤ 1/B^2 := by
  rw [clock_eq hT hB le_rfl,sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity)]
  unfold horizon
  linarith [Nat.lt_floor_add_one (B^2*T)]

omit [Fintype S] in
theorem path_start (hT : 0 ≤ T) (B : ℝ) :
    center (Wiener.project X T (Q.scaledPath Y i T B u)) =
      Wiener.project X T (Q.scaledPath Y i T B u) := by
  apply ContinuousMap.ext
  intro s
  rw [center_apply,extend_mem _ 0 ⟨le_rfl,hT⟩]
  change _ - X (Q.scaledPath Y i T B u ⟨0,le_rfl,hT⟩) = _
  rw [Q.scaledPath_zero Y i hT,map_zero,sub_zero]

theorem read_bound (hB : 0 < B) (hj : j ≤ horizon T B)
    (hu : ∀ i, ‖Q.corrector o (Q.row Y) i‖ ≤ U) :
    dist (readUse Q Y X i B u j)
      (center (Wiener.project X T (Q.scaledPath (Q.correct o Y) i T B u)) (clock hT B j)) ≤
      ‖X‖*(2*U)/B := by
  rw [path_start _ _ _ _ _ hT]
  simp only [readUse,Wiener.project,scaledPath,ContinuousMap.coe_mk,clock_eq hT hB hj,
    mul_div_cancel₀ _ (sq_pos_of_pos hB).ne',line_at_nat,map_smul,← smul_sub,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hB),dist_eq_norm_sub,← map_sub,partialSum,telescope]
  have he : ‖Q.accumulated Y i (u.take j) -
      (Q.accumulated Y i (u.take j) + Q.corrector o (Q.row Y) (Q.last i (u.take j)) -
        Q.corrector o (Q.row Y) i)‖ ≤ 2*U := by
    rw [sub_sub_eq_add_sub,add_sub_add_left_eq_sub,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (hu _) (hu _))
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((X.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg _))) (inv_pos.mpr hB).le

omit [Fintype S] in
theorem physical_osc (hB : 0 < B) (hk : ∀ i a, ‖Y i a‖ ≤ K) (hK : 0 ≤ K) :
    Osc (Wiener.project X T (Q.scaledPath Y i T B u)) (1/B^2) (‖X‖*K/B) := by
  have ordered (s r : Wiener.Time T) (hs : s ≤ r) (hd : dist r s ≤ 1/B^2) :
      dist (Wiener.project X T (Q.scaledPath Y i T B u) r)
        (Wiener.project X T (Q.scaledPath Y i T B u) s) ≤ ‖X‖*K/B := by
    simp only [Wiener.project,scaledPath,ContinuousMap.coe_mk,map_smul,← smul_sub,norm_smul,
      Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hB),dist_eq_norm_sub,← map_sub]
    rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ r.val from hs)),
      le_div_iff₀ (by positivity)] at hd
    have hl := Q.line_bound hk hK i u (mul_nonneg (sq_nonneg B) s.property.1)
      (mul_le_mul_of_nonneg_left (show s.val ≤ r.val from hs) (sq_nonneg B))
    have hr := hl.trans (mul_le_of_le_one_right hK (by linarith))
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((X.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hr (norm_nonneg _))) (inv_pos.mpr hB).le
  intro s r hd
  rcases le_total r s with h|h
  · exact ordered r s h hd
  · rw [dist_comm]
    exact ordered s r h ((dist_comm ..).trans_le hd)

end RenewableSelfRevision.Nonlinear
