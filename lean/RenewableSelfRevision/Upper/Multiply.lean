import RenewableSelfRevision.Markov.History
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! Products of upper block bounds along a finite Markov edge process.
No independence of adjacent blocks or conditional survival is assumed. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov Finset
open scoped Classical
variable {S A : Type*} [Fintype A] (Q : Law S A)

def pay (c : S → List A → ℝ) (i : S) (F : List A → Prop) (w : List A) : ℝ :=
  if F w then Real.exp (c i w) else 0

def containsBlocks (Q : Law S A) (N : ℕ) (H : S → List A → Prop)
    (i : S) (F : List A → Prop) : Prop :=
  ∀ u v w, v.length = N → F (u ++ v ++ w) → H (Q.last i u) v

theorem expect_mul (n : ℕ) (i : S) (f : List A → ℝ) (r : ℝ) :
    Q.expect n i (fun w => f w * r) = Q.expect n i f * r := by
  simp [Law.expect,sum_mul,mul_assoc]

theorem expect_mul_left (n : ℕ) (i : S) (f : List A → ℝ) (r : ℝ) :
    Q.expect n i (fun w => r * f w) = r * Q.expect n i f := by
  simp_rw [mul_comm r]
  exact expect_mul Q n i f r

theorem repeated (c : S → List A → ℝ)
    (hc : ∀ i u v, c i (u++v) = c i u + c (Q.last i u) v)
    {N : ℕ} (H : S → List A → Prop)
    (hb : ∀ i, Q.expect N i (pay c i (H i)) ≤ 1)
    {r : ℕ} {D : ℝ} (hd : ∀ i, Q.expect r i (fun w => Real.exp (c i w)) ≤ Real.exp D)
    (k : ℕ) (i : S) (F : List A → Prop) (hf : containsBlocks Q N H i F) :
    Q.expect (N*k+r) i (pay c i F) ≤ Real.exp D := by
  induction k generalizing i F with
  | zero =>
    rw [Nat.mul_zero,zero_add]
    refine le_trans (Q.expect_mono ?_) (hd i)
    intro w _
    unfold pay
    split <;> simp [Real.exp_nonneg]
  | succ k ih =>
    rw [Nat.mul_succ,add_comm (N*k) N,add_assoc,Law.expect_split]
    calc
      _ ≤ Q.expect N i (fun u => pay c i (H i) u * Real.exp D) := by
        apply Q.expect_mono
        intro u hu
        by_cases hu' : H i u
        · have hs : containsBlocks Q N H (Q.last i u) (fun v => F (u++v)) := by
            intro a b d len h
            rw [← Law.last_append]
            exact hf (u++a) b d len (by simpa only [List.append_assoc] using h)
          have he : (fun w => pay c i F (u++w)) =
              (fun w => Real.exp (c i u) * pay c (Q.last i u) (fun v => F (u++v)) w) := by
            funext w
            by_cases h : F (u++w) <;> simp [pay,h,hc,Real.exp_add]
          rw [he,expect_mul_left,show pay c i (H i) u = _ from if_pos hu']
          exact mul_le_mul_of_nonneg_left (ih _ _ hs) (Real.exp_pos _).le
        · have e (w : List A) : ¬ F (u++w) := fun h =>
            hu' (hf [] u w hu (by simpa using h))
          simp [pay,e,hu',Law.expect_const]
      _ ≤ _ := by
        rw [expect_mul]
        exact (mul_le_mul_of_nonneg_right (hb i) (Real.exp_pos _).le).trans_eq (one_mul _)

variable [Fintype S]

theorem repeat_bound (c : S → List A → ℝ)
    (hc : ∀ i u v, c i (u++v) = c i u + c (Q.last i u) v)
    {N : ℕ} (hn : 0 < N) (H : S → List A → Prop)
    (hb : ∀ i, Q.expect N i (pay c i (H i)) ≤ 1) :
    ∃ D : ℝ, ∀ n i F, containsBlocks Q N H i F →
      Q.expect n i (pay c i F) ≤ Real.exp D := by
  let f (p : S × Fin N) := |Q.expect p.2.val p.1 (fun w => Real.exp (c p.1 w))|
  let D := ∑ p, f p
  refine ⟨D,?_⟩
  intro n i F hf
  have hd (j : S) : Q.expect (n%N) j (fun w => Real.exp (c j w)) ≤ Real.exp D := by
    have h : f (j,⟨n%N,Nat.mod_lt _ hn⟩) ≤ D :=
      single_le_sum (f:=f) (fun _ _ => abs_nonneg _) (mem_univ _)
    exact (le_abs_self _).trans (h.trans
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp D)))
  simpa only [Nat.div_add_mod] using repeated Q c hc H hb hd (n/N) i F hf

theorem normalize_blocks (c : S → List A → ℝ)
    (hc : ∀ i u v, c i (u++v) = c i u + c (Q.last i u) v)
    {N : ℕ} (hn : 0 < N) (H : S → List A → Prop) {a : ℝ}
    (hb : ∀ i, Q.expect N i (pay c i (H i)) ≤ Real.exp (N*a)) :
    ∃ D : ℝ, ∀ n i F, containsBlocks Q N H i F →
      Q.expect n i (pay c i F) ≤ Real.exp (n*a + D) := by
  let d (i : S) (w : List A) := c i w - w.length*a
  have hd (i : S) (u v : List A) : d i (u++v) = d i u + d (Q.last i u) v := by
    simp [d,hc]
    ring
  have eq (n : ℕ) (i : S) (F : List A → Prop) :
      Q.expect n i (pay c i F) = Real.exp (n*a) * Q.expect n i (pay d i F) := by
    rw [← expect_mul_left]
    refine Q.expect_congr fun w hw _ => ?_
    by_cases h : F w
    · simp only [pay,if_pos h,d,hw,← Real.exp_add,add_sub_cancel]
    · simp [pay,h]
  have h1 (i : S) : Q.expect N i (pay d i (H i)) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (Real.exp_pos (N*a))
    rw [← eq,mul_one]
    exact hb i
  obtain ⟨D,hD⟩ := repeat_bound Q d hd hn H h1
  refine ⟨D,?_⟩
  intro n i F hf
  rw [eq,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (hD n i F hf) (Real.exp_pos _).le

end RenewableSelfRevision.Upper
