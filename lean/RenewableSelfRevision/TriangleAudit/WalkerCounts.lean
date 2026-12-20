import RenewableSelfRevision.Triangle.Walkers
import RenewableSelfRevision.Triangle.Ordered

/-!
# From ordered-walker determinants to finite counts

Only determinant eigenvectors enter the count estimates here. A perturbation
by a scalar spill weight has an exact correction at the two outer walls.
-/

noncomputable section
namespace RenewableSelfRevision.TriangleAudit
open Triangle Triangle.Act Triangle.Walkers Real Finset Filter Topology
open scoped Classical

variable {b n : ℕ}

def wallCount (s : State) : ℝ :=
  (if s.1 = 0 then 1 else 0) + (if s.2 = 0 then 1 else 0)

theorem weighted_identity (q : ℝ) (g : State → ℝ) (s : State) (hs : Valid b s) :
    kernel b q g s = kernel b 0 g s + wallCount s*q*g s/4 := by
  rw [kernel_four,kernel_four]
  have hl : Valid b (step s addL) := by simp only [Valid,step] at *; omega
  have hr : Valid b (step s addR) := by simp only [Valid,step] at *; omega
  rcases s with ⟨_|i,_|j⟩ <;>
    simp only [single,spill,if_pos hl,if_pos hr,pow_zero,wallCount] <;> simp [step] <;> ring

theorem killed_upper (q : ℝ) (hq : 0 ≤ q) (s : State) (hs : Valid b s) :
    kernel b q (killed b) s ≤ (factorA b + q/2) * killed b s := by
  rw [weighted_identity _ _ _ hs,killed_eigen _ _ hs]
  have h : wallCount s ≤ 2 := by unfold wallCount; split_ifs <;> norm_num
  have hh := mul_le_mul_of_nonneg_right h (mul_nonneg hq (killed_pos b _ hs).le)
  linarith

theorem count_comparison {g : State → ℝ} {r : ℝ}
    (S : ℕ → Finset (List Act)) (h : PositiveOn b g)
    (hs : ∀ n, S n ⊆ live b full n)
    (he : ∀ n : ℕ, (∑ w ∈ S n, g (finish full w)) = (4*r)^n * g full) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      c*(4*r)^n ≤ ((S n).card:ℝ) ∧ ((S n).card:ℝ) ≤ C*(4*r)^n := by
  obtain ⟨a,d,ha,hd,hf⟩ := bounds h
  have hp := h _ (full_valid b)
  refine ⟨g full/d,g full/a,div_pos hp hd,div_pos hp ha,fun n => ?_⟩
  have hw := sum_bounds (hs n) hf
  rw [he] at hw
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith only [hw.2]
  · rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [hw.1]

theorem determinant_clean (b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c*(4*factorA b)^n ≤ ((clean b n).card:ℝ) := by
  have he (n : ℕ) := volume_exact (killed_eigen b) n full (full_valid b)
  simp_rw [clean_volume] at he
  obtain ⟨c,_,hc,_,h⟩ := count_comparison _ (killed_pos b) (fun _ => filter_subset _ _) he
  exact ⟨c,hc,fun n => (h n).1⟩

theorem determinant_live (b : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
      c*(4*factorB b)^n ≤ ((live b full n).card:ℝ) ∧
      ((live b full n).card:ℝ) ≤ C*(4*factorB b)^n := by
  have he (n : ℕ) := volume_exact (held_eigen b) n full (full_valid b)
  simp_rw [unit_volume] at he
  exact count_comparison _ (held_pos b) (fun _ => Subset.refl _) he


theorem determinant_weighted (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ n : ℕ,
    ((events b false q n).card:ℝ) * q ^ ((b:ℝ) + n*q) ≤
      C * (4 * (factorA b + q/2))^n := by
  obtain ⟨a,_,ha,_,h⟩ := bounds (killed_pos b)
  refine ⟨killed b full/a,div_pos (killed_pos b _ (full_valid b)) ha,?_⟩
  intro q hq h1 n
  have hh := volume_upper hq.le
    (add_nonneg (factorA_pos hb).le (half_pos hq).le) (killed_upper q hq.le)
    n full (full_valid b)
  have he : (∑ w ∈ events b false q n, q^((b:ℝ)+n*q) * a) ≤ volume b q (killed b) full n := by
    refine le_trans (sum_le_sum (g := fun w => q^(lost full w) * killed b (finish full w)) ?_)
      (sum_le_sum_of_subset_of_nonneg (band_live ..) ?_)
    · intro w hw
      have hw' := Real.rpow_le_rpow_of_exponent_ge hq h1 (band_loss hw)
      rw [Real.rpow_natCast] at hw'
      have hs := terminal_valid ((live_mem ..).mp (band_live b n false _ hw)).2
      exact mul_le_mul hw' (h _ hs).1 ha.le (pow_nonneg hq.le _)
    · intro w hw _
      exact mul_nonneg (pow_nonneg hq.le _) (killed_pos b _
        (terminal_valid ((live_mem ..).mp hw).2)).le
  rw [sum_const,nsmul_eq_mul] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith only [he.trans hh]

theorem determinant_upper (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ n : ℕ, 0 < n →
    0 < ((events b false q n).card:ℝ) →
    currentRate b false q n ≤ log (factorA b + q/2) - q*log q + (log C - b*log q)/n := by
  obtain ⟨C,hC,h⟩ := determinant_weighted hb
  refine ⟨C,hC,fun q hq h1 n hn hs => ?_⟩
  have hm := log_le_log (mul_pos hs (rpow_pos_of_pos hq _)) (h q hq h1 n)
  have ha := factorA_pos hb
  rw [log_mul hs.ne' (by positivity),log_rpow hq,log_mul hC.ne' (by positivity),
    log_pow,log_mul (by norm_num) (by positivity)] at hm
  rw [currentRate,rate_eq hs,div_le_iff₀ (by positivity : 0 < (n:ℝ)),
      add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith


end RenewableSelfRevision.TriangleAudit

