import RenewableSelfRevision.Ensemble.Polynomial

open Real Set Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble

variable {I : Type*} [Fintype I] {r : I → ℝ} {k : I → ℕ} {f : I → ℕ → ℝ}

theorem finite_constants (h : ∀ i, powerBounds (f i) (r i) (k i))
    (hr : ∀ i, 0 < r i) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ i n, c*comparisonTerm (k i) (r i) n ≤ f i n ∧
      f i n ≤ C * comparisonTerm (k i) (r i) n := by
  unfold powerBounds at h
  choose x y hx hy he using h
  obtain ⟨b,hb,hb'⟩ := finite_ratio (fun _ => 1) hx
  obtain ⟨B,hB,hB'⟩ := finite_bound y
  refine ⟨1/b,B,one_div_pos.mpr hb,hB,fun i n => ?_⟩
  have hh := (term_pos (hr i) (k i) n).le
  have hl : 1/b ≤ x i := (div_le_iff₀' hb).mpr (hb' i)
  have he' := he i n
  simp only [mul_assoc] at he'
  exact ⟨(mul_le_mul_of_nonneg_right hl hh).trans he'.1,
    he'.2.trans (mul_le_mul_of_nonneg_right (hB' i) hh)⟩

theorem catalogue (h : ∀ i, powerBounds (f i) (r i) (k i))
    (hr : ∀ i, 0 < r i) {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p w : I → ℝ, (∀ i, 0 ≤ p i) →
      (∀ i, a*p i ≤ w i ∧ w i ≤ A*p i) → ∀ n : ℕ,
      let v := ∑ i, p i*comparisonTerm (k i) (r i) n
      (∑ i, w i * f i n) ∈ Set.Icc (c*v) (C*v) := by
  obtain ⟨c,C,hc,hC,h'⟩ := finite_constants h hr
  refine ⟨a*c,A*C,mul_pos ha hc,mul_pos hA hC,fun p w hp hw n => ?_⟩
  dsimp only
  constructor
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have ht := term_pos (hr i) (k i) n
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hw i).1 (h' i n).1 (by positivity) ((mul_nonneg ha.le (hp _)).trans (hw i).1)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_mul_mul_comm]
  exact mul_le_mul (hw i).2 (h' i n).2 ((h i).pos (hr i) n).le (mul_nonneg hA.le (hp _))

def biggest (r : I → ℝ) (k : I → ℕ) (j : I) :=
  ∀ i, r i < r j ∨ r i = r j ∧ k i ≤ k j

theorem choose_rank [Nonempty I] (r : I → ℝ) (k : I → ℕ) :
    ∃ j, biggest r k j := by
  classical
  obtain ⟨i,_,hi⟩ := exists_max_image univ r univ_nonempty
  obtain ⟨j,hj,h⟩ := exists_max_image (univ.filter fun x => r x = r i) k
    ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  refine ⟨j,fun x => ?_⟩
  rw [(mem_filter.mp hj).2]
  rcases (hi x (mem_univ _)).lt_or_eq with hx|hx
  · exact Or.inl hx
  exact Or.inr ⟨hx,h x (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩

theorem champion (h : ∀ i, powerBounds (f i) (r i) (k i))
    (hr : ∀ i, 0 < r i) {j : I} (hj : biggest r k j)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : 0 < w j) :
    powerBounds (fun n => ∑ i, w i*f i n) (r j) (k j) := by
  obtain ⟨c,C,hc,hC,h'⟩ := finite_constants h hr
  have hh (i : I) : ∃ a : ℝ, 0 < a ∧ ∀ n, f i n ≤ a*comparisonTerm (k j) (r j) n := by
    rcases hj i with hi|⟨he,hi⟩
    · obtain ⟨a,ha,h₁⟩ := power_shift (k i) (hr i).le hi (C:=C)
      refine ⟨a,ha,fun n => (h' i n).2.trans ?_⟩
      rw [comparisonTerm,←mul_assoc]
      exact (h₁ n).trans (mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left (pow_pos (hr j) n).le (one_le_pow₀ (by simp))) ha.le)
    refine ⟨C,hC,fun n => (h' i n).2.trans ?_⟩
    rw [he,comparisonTerm,comparisonTerm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by simp) hi) (pow_pos (hr j) n).le) hC.le
  choose A hA hu using hh
  have hl : 0 < ∑ i, w i*A i := sum_pos' (fun i _ => mul_nonneg (hw i) (hA i).le)
    ⟨j,mem_univ _,mul_pos hw' (hA j)⟩
  refine ⟨w j*c,_,mul_pos hw' hc,hl,fun n => ⟨?_,?_⟩⟩
  · refine le_trans ?_ (single_le_sum (s:=univ) (f:=fun i => w i*f i n)
      (fun i _ => mul_nonneg (hw i) ((h i).pos (hr i) n).le) (mem_univ j))
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h' j n).1 hw'.le
  rw [mul_assoc,sum_mul]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_left (hu i n) (hw i)).trans_eq (mul_assoc ..).symm

end RenewableSelfRevision.Ensemble
