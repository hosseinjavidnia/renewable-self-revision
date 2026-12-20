import RenewableSelfRevision.Perron.Drift
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Algebra.Order.LiminfLimsup

set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Perron.Block
open Filter Finset
open scoped Topology
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (P : Block S A)

/-- No limit or lower bound for successful masses is needed. -/
def factor (u : ℕ → ℝ) : ℝ := limsup (fun n : ℕ => u n ^ (1 / (n:ℝ))) atTop

theorem root_geometric {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => (C * r^n) ^ (1/(n:ℝ))) atTop (𝓝 r) := by
  have hh : Tendsto (fun n : ℕ => C^(1/(n:ℝ)) * r) atTop (𝓝 r) := by
    have h := (tendsto_const_nhds (x := C)).rpow tendsto_one_div_atTop_nhds_zero_nat (Or.inl hC.ne')
    simpa only [Real.rpow_zero, one_mul] using h.mul_const r
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.mul_rpow hC.le (pow_nonneg hr n),one_div,Real.pow_rpow_inv_natCast hr hn.ne']

theorem factor_le {C r : ℝ} (hC : 0 < C) (hr : 0 ≤ r) {u : ℕ → ℝ}
    (hu : ∀ n, 0 ≤ u n) (hub : ∀ n, u n ≤ C * r^n) : factor u ≤ r := by
  have hi : (fun n : ℕ => u n ^ (1/(n:ℝ))) ≤ᶠ[atTop]
      (fun n : ℕ => (C * r^n) ^ (1/(n:ℝ))) :=
    Eventually.of_forall fun n => Real.rpow_le_rpow (hu n) (hub n)
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
  have hs := root_geometric hC hr
  have hl := isCoboundedUnder_le_of_eventually_le (f := fun n : ℕ => u n ^ (1/(n:ℝ))) atTop
    (Eventually.of_forall fun n => Real.rpow_nonneg (hu n) _)
  exact (limsup_le_limsup hi hl hs.isBoundedUnder_le).trans_eq hs.limsup_eq

theorem weight_nn (i : S) (w : List A) : 0 ≤ P.weight i w := by
  rw [P.eigen.telescoping]
  exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg P.eigen.pos.le _)
    (P.eigen.positive i).le) (P.eigen.positive _).le) (P.eigen.law.weightPath_nn _ _)

theorem shadow_upper (i : S) (n : ℕ) (F : Finset (List A))
    (hF : ∀ w ∈ F, List.length w = n) :
    ∑ w ∈ F, P.weight i w ≤
      P.distortion * P.eigen.root^n * ∑ w ∈ F, P.eigen.law.weightPath i w := by
  rw [mul_sum]
  refine sum_le_sum fun w hw => ?_
  rw [P.eigen.telescoping,hF w hw,mul_div_assoc,mul_comm P.distortion]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (P.distortion_bound _ _) (pow_nonneg P.eigen.pos.le _))
    (P.eigen.law.weightPath_nn _ _)

theorem shadow_lower (i : S) (n : ℕ) (F : Finset (List A))
    (hF : ∀ w ∈ F, List.length w = n) :
    P.distortion⁻¹ * P.eigen.root^n * ∑ w ∈ F, P.eigen.law.weightPath i w ≤
      ∑ w ∈ F, P.weight i w := by
  rw [mul_sum]
  refine sum_le_sum fun w hw => ?_
  rw [P.eigen.telescoping,hF w hw,mul_div_assoc,mul_comm (P.distortion⁻¹)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (pow_nonneg P.eigen.pos.le _)) (P.eigen.law.weightPath_nn _ _)
  simpa only [one_div, inv_div] using one_div_le_one_div_of_le
    (div_pos (P.eigen.positive (P.eigen.law.last i w)) (P.eigen.positive i))
    (P.distortion_bound _ _)

theorem unrestricted_rate (i : S) :
    Tendsto (fun n : ℕ => (∑ w ∈ Markov.histories A n, P.weight i w) ^ (1 / (n:ℝ)))
      atTop (𝓝 P.eigen.root) := by
  have hc : 0 < P.distortion := zero_lt_one.trans_le P.distortion_ge
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (root_geometric (inv_pos.mpr hc) P.eigen.pos.le)
    (root_geometric hc P.eigen.pos.le) ?_ ?_
  · intro n
    apply Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hc.le) (pow_nonneg P.eigen.pos.le _)) _
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
    simpa only [P.eigen.law.totalPath, mul_one] using
      P.shadow_lower i n (Markov.histories A n) (fun w => (Markov.mem_histories n w).mp)
  · intro n
    apply Real.rpow_le_rpow (sum_nonneg fun w _ => P.weight_nn i w) _
      (div_nonneg zero_le_one (Nat.cast_nonneg _))
    simpa only [P.eigen.law.totalPath, mul_one] using
      P.shadow_upper i n (Markov.histories A n) (fun w => (Markov.mem_histories n w).mp)

theorem unrestricted_positive (i : S) (n : ℕ) :
    0 < ∑ w ∈ Markov.histories A n, P.weight i w := by
  apply lt_of_lt_of_le _ (P.shadow_lower i n (Markov.histories A n)
    (fun w => (Markov.mem_histories n w).mp))
  rw [P.eigen.law.totalPath, mul_one]
  exact mul_pos (inv_pos.mpr (zero_lt_one.trans_le P.distortion_ge)) (pow_pos P.eigen.pos n)

theorem mgf_rate (Y : S → A → ℝ) (i : S) (t : ℝ) :
    Tendsto (fun n : ℕ => Real.log (∑ w ∈ Markov.histories A n,
      P.weight i w * Real.exp (t * P.eigen.law.accumulated Y i w)) / n)
      atTop (𝓝 (P.pressure Y t)) := by
  simp_rw [← P.tilt_weight Y t]
  have h := ((P.tilt Y t).unrestricted_rate i).log (P.tilt Y t).eigen.pos.ne'
  exact h.congr' (Eventually.of_forall fun n => by
    dsimp only
    rw [Real.log_rpow ((P.tilt Y t).unrestricted_positive i n),one_div,div_eq_mul_inv,mul_comm])

/-- The state type of the lifted law can differ from that of the primary block.
The required transfer is equality of the shadow history weights on the events. -/
theorem dual_factor {Z : Type*} [Fintype Z] [Nonempty Z] (Q : Markov.Law Z A)
    (Y : Z → A → ℝ) (o : Z) (hm : 0 < Q.mean o (Q.row Y)) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Real.exp ((ofLaw Q).pressure Y (-s)) < 1 ∧
      ∀ (B : ℝ) (i : S) (z : Z) (F : ℕ → Finset (List A)),
      (∀ n w, w ∈ F n → List.length w = n) →
      (∀ n w, w ∈ F n → P.eigen.law.weightPath i w = Q.weightPath z w) →
      (∀ n w, w ∈ F n → 0 < Q.weightPath z w → Q.accumulated Y z w ≤ B) →
      factor (fun n => ∑ w ∈ F n, P.weight i w) / P.eigen.root ≤
        Real.exp ((ofLaw Q).pressure Y (-s)) := by
  filter_upwards [normalized_loss Y o Q hm] with s h
  obtain ⟨hl,C,hC,hq⟩ := h
  refine ⟨hl,?_⟩
  intro B i z F hF hW hB
  rw [div_le_iff₀ P.eigen.pos, mul_comm]
  apply factor_le (C := P.distortion * C * Real.exp (s*B)) _ (mul_pos P.eigen.pos
    (Real.exp_pos _)).le (fun n => sum_nonneg fun w _ => P.weight_nn i w)
  · intro n
    apply le_trans (P.shadow_upper i n (F n) (hF n))
    rw [sum_congr rfl (hW n)]
    apply le_trans (mul_le_mul_of_nonneg_left (hq B z n (F n) (hF n) (hB n))
      (mul_nonneg (zero_le_one.trans P.distortion_ge) (pow_nonneg P.eigen.pos.le n)))
    rw [Real.exp_add,Real.exp_nat_mul,mul_pow]
    exact le_of_eq (by ring)
  · exact mul_pos (mul_pos (zero_lt_one.trans_le P.distortion_ge)
      (zero_lt_one.trans_le hC)) (Real.exp_pos _)

end RenewableSelfRevision.Perron.Block
