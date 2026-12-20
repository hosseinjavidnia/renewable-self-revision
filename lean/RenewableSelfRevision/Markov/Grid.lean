import RenewableSelfRevision.Markov.Driver
import RenewableSelfRevision.Wiener.Refinement

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset MeasureTheory
open scoped NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℝ} {m : ℕ}

def toTime (t : Time T) : ℝ≥0 := ⟨t,t.property.1⟩

theorem grid_exists (hT : 0 ≤ T) (u : Fin m → Time T) (a : Fin m → E →L[ℝ] ℝ) :
    ∃ (t : ℕ → ℝ≥0) (g : ℕ → E →L[ℝ] ℝ) (n : ℕ),
      Monotone t ∧ t 0 = 0 ∧ (t n:ℝ) ≤ T ∧
        ∀ x : ℝ≥0 → E, x 0 = 0 →
          (∑ j, a j (x (toTime (u j)))) =
          ∑ k ∈ range n, g k (x (t (k+1)) - x (t k)) := by
  let D := univ.image (fun i => toTime (u i))
  have memD (i) : toTime (u i) ∈ D := mem_image.mpr ⟨i,mem_univ _,rfl⟩
  let t := Wiener.grid D
  have hh (i : Fin m) : ∃ k, k ≤ D.card ∧ t k = toTime (u i) :=
    Wiener.grid_covers D ⟨_,memD i⟩
  choose q le eq using hh
  let g (k : ℕ) := ∑ j : Fin m, if k < q j then a j else 0
  refine ⟨t,g,D.card,Wiener.grid_mono D,rfl,?_,?_⟩
  · have sup : D.sup id ≤ (⟨T,hT⟩ : ℝ≥0) := by
      refine Finset.sup_le ?_
      intro y hy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact (u i).property.2
    have e : t (D.card+1) = D.sup id := by simp [t,Wiener.grid]
    exact (NNReal.coe_le_coe.mpr (((Wiener.grid_mono D (Nat.le_succ D.card)).trans_eq e).trans sup))
  · intro x hx
    simp only [g,ContinuousLinearMap.sum_apply]
    rw [sum_comm (s := range D.card)]
    refine sum_congr rfl fun j _ => ?_
    have e : (range D.card).filter (fun k => k < q j) = range (q j) := by
      ext k
      simp only [mem_filter,mem_range]
      exact and_iff_right_of_imp fun h => lt_of_lt_of_le h (le j)
    calc
      _ = a j (∑ k ∈ range (q j), (x (t (k+1)) - x (t k))) := by
        rw [sum_range_sub (fun k => x (t k)),eq j,show t 0 = 0 by rfl,hx,sub_zero]
      _ = _ := by
        rw [← e,map_sum,sum_filter]
        exact sum_congr rfl fun k _ => by split_ifs <;> simp

variable {S A : Type*} [Fintype A] (Q : Law S A) (M : S → A → E) [CompleteSpace E]

def sample (M : S → A → E) (i : S) (B : ℝ) (v : List A) (u : ℝ≥0) :=
  B⁻¹ • Q.partialSum M i v (horizon u B)

omit [CompleteSpace E] in
theorem sample_zero (i : S) (B : ℝ) (v : List A) : Q.sample M i B v 0 = 0 := by
  simp [sample,horizon,partialSum,accumulated]

theorem sample_score {t : ℕ → ℝ≥0} (ht : Monotone t) (hz : t 0 = 0)
    (g : ℕ → E →L[ℝ] ℝ) (n : ℕ) (B : ℝ) (i : S) (v : List A) :
    (∑ k ∈ range n, g k (Q.sample M i B v (t (k+1)) - Q.sample M i B v (t k))) =
      B⁻¹ * Q.score M B (chunks t (fun k => dir (g k)) n) i v := by
  rw [score_ticks Q M ht hz,mul_sum]
  exact sum_congr rfl fun k _ => by
    rw [dir_eval,sample,sample,← smul_sub,map_smul,smul_eq_mul]
    rfl

theorem full_horizon {t : ℕ → ℝ≥0} (ht : Monotone t) (hz : t 0 = 0)
    (g : ℕ → E →L[ℝ] ℝ) {n : ℕ} (htn : (t n:ℝ) ≤ T) (B : ℝ) (i : S) :
    let w := chunks t (fun k => dir (g k)) n
    Q.expect (horizon T B) i (fun v => phase B⁻¹ (Q.score M B w i v)) =
      Q.expect (steps B w) i (fun v => phase B⁻¹ (Q.score M B w i v)) := by
  intro w
  have h : steps B w ≤ horizon T B := by
    unfold w
    rw [steps_ticks ht hz]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left htn (sq_nonneg _))
  have e := Q.expect_prefix (steps B w) (horizon T B - steps B w) i
    (fun v => phase B⁻¹ (Q.score M B w i v))
  simpa only [Nat.add_sub_of_le h,score_prefix] using e

end RenewableSelfRevision.Markov.Law
