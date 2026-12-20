import RenewableSelfRevision.TraceWalk.Basic
import RenewableSelfRevision.Markov.History

/-! A one-state labelled Markov realization of the walk probabilities. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Markov

theorem clock_pos (hv : ∀ i, 0 < v i) : 0 < clock v := by
  have hh := Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hv i).le)
  unfold clock
  positivity

theorem prob_nonneg (hv : ∀ i, 0 < v i) (a : Step ι) : 0 ≤ prob v a := by
  have hc := clock_pos v hv
  rcases a with _|⟨i,b⟩
  · rw [prob,sub_nonneg,div_le_iff₀ hc,one_mul,clock]
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hv i).le)]
  · exact div_nonneg (hv i).le (by positivity)

theorem sum_step {F : Type*} [AddCommMonoid F] (f : Step ι → F) :
    ∑ a, f a = f none + ∑ i, (f (some (i,true)) + f (some (i,false))) := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp

theorem prob_sum : ∑ a, prob v a = 1 := by
  rw [sum_step,prob]
  have he (i : ι) : prob v (some (i,true)) + prob v (some (i,false)) = v i / clock v := by
    rw [prob,prob]
    by_cases h : clock v = 0
    · simp [h]
    field_simp
    ring
  simp_rw [he,← Finset.sum_div]
  ring

def chain (hv : ∀ i, 0 < v i) : Law Unit (Step ι) where
  dest _ _ := ()
  p _ := prob v
  nn _ := prob_nonneg v hv
  total _ := prob_sum v
  reach _ _ := .refl

omit [Fintype ι] in
theorem tilt_pos (a : Step ι) : 0 < tilt v m B a := by
  rcases a with _|⟨i,_|_⟩ <;> simp [tilt,Real.exp_pos]

omit [Fintype ι] in
theorem advance_nn {B : ℝ} (hb : 0 < B) {x : ι → ℝ} (hx : 0 ≤ x) (a : Step ι) :
    0 ≤ advance B x a := by
  rcases a with _|⟨i,_|_⟩
  · exact hx
  · rw [advance]
    split_ifs with h
    · exact hx
    apply sub_nonneg.mpr
    intro j
    by_cases he : j = i
    · subst j; simpa using (le_of_not_gt h)
    · simpa [Pi.single_eq_of_ne he] using (hx j : 0 ≤ x j)
  · apply add_nonneg hx
    intro j
    by_cases he : j = i
    · subst j; simpa using hb.le
    · simp [Pi.single_eq_of_ne he]

theorem mass_nn (hv : ∀ i, 0 < v i) (n : ℕ) (x : ι → ℝ) :
    0 ≤ mass v m G B n x := by
  induction n generalizing x with
  | zero => rw [mass]; split <;> simp
  | succ n ih =>
    rw [mass]
    split
    · exact Finset.sum_nonneg fun a _ => mul_nonneg
        (mul_nonneg (prob_nonneg v hv a) (tilt_pos v m B a).le) (ih _)
    · exact le_rfl

end RenewableSelfRevision.TraceWalk
