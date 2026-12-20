import RenewableSelfRevision.TraceWalk.Prob

/-! Prefix inequalities distinguishing attempted from accepted motion.
Rejected negative steps at a face cost at most one mesh width altogether. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Markov
variable (x : ι → ℝ) (w : List (Step ι))

def attempted (B : ℝ) : Step ι → (ι → ℝ)
  | none => 0
  | some (i,true) => Pi.single i B⁻¹
  | some (i,false) => -Pi.single i B⁻¹

def net (B : ℝ) (w : List (Step ι)) := (w.map (attempted B)).sum

def state (B : ℝ) (x : ι → ℝ) (w : List (Step ι)) := w.foldl (advance B) x

def accepted (G : Set (ι → ℝ)) (B : ℝ) (x : ι → ℝ) (w : List (Step ι)) :=
  ∀ k : ℕ, state B x (w.take k) ∈ G

def multiplier (v m : ι → ℝ) (B : ℝ) (w : List (Step ι)) := (w.map (tilt v m B)).prod

def scored (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ) (x : ι → ℝ) (w : List (Step ι)) :=
  if accepted G B x w then multiplier v m B w else 0

omit [Fintype ι] in
theorem accepted_cons (a : Step ι) :
    accepted G B x (a::w) ↔ x ∈ G ∧ accepted G B (advance B x a) w := by
  constructor
  · intro h
    exact ⟨h 0,fun k => h (k+1)⟩
  · rintro ⟨h,hh⟩ (_|k)
    · exact h
    · exact hh k

theorem expectation (hv : ∀ i, 0 < v i) (n : ℕ) :
    mass v m G B n x = (chain v hv).expect n () (scored v m G B x) := by
  induction n generalizing x with
  | zero => simp [Law.expect_zero,mass,scored,accepted,state,multiplier]
  | succ n ih =>
    rw [mass,Law.expect_succ]
    by_cases h : x ∈ G
    · rw [if_pos h]
      apply Finset.sum_congr rfl
      intro a _
      rw [ih]
      simp only [Law.expect,smul_eq_mul,chain,scored,accepted_cons,h,true_and,
        multiplier,List.map_cons,List.prod_cons,mul_assoc,Finset.mul_sum,mul_ite,mul_zero]
      exact Finset.sum_congr rfl fun _ _ => by split <;> ring
    · simp [scored,accepted_cons,h,Law.expect_const]

variable {B x}

omit [Fintype ι] in
theorem state_nn (hB : 0 < B) (hx : 0 ≤ x) : 0 ≤ state B x w := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (advance_nn hB hx a)

omit [Fintype ι] in
theorem advance_bounds (hB : 0 < B) (a : Step ι) (i : ι) :
    x i + attempted B a i ≤ advance B x a i ∧
    (advance B x a i = x i + attempted B a i ∨ advance B x a i < B⁻¹) := by
  rcases a with _|⟨j,_|_⟩
  · simp [attempted,advance]
  · rw [attempted,advance,Pi.neg_apply,← sub_eq_add_neg]
    split_ifs with h
    · by_cases he : i = j
      · subst i; simp [h,hB.le]
      · simp [Pi.single_eq_of_ne he]
    · simp
  · simp [advance,attempted]

omit [Fintype ι] in
theorem state_bound (hB : 0 < B) (i : ι) :
    x i + net B w i ≤ state B x w i := by
  induction w generalizing x with
  | nil => simp [net,state]
  | cons a w ih =>
    change _ ≤ state B (advance B x a) w i
    refine le_trans ?_ (ih (x:=advance B x a))
    change x i + (attempted B a i + net B w i) ≤ _
    rw [← add_assoc]
    exact add_le_add_right (advance_bounds (x:=x) hB a i).1 _

omit [Fintype ι] in
theorem state_prefix (hB : 0 < B) (hx : 0 ≤ x) (i : ι) (k : ℕ) :
    net B w i - net B (w.take k) i ≤ state B x w i := by
  have hh := state_bound (x:=state B x (w.take k)) (w.drop k) hB i
  have he : state B (state B x (w.take k)) (w.drop k) = state B x w := by
    simp [state,← List.foldl_append]
  rw [he] at hh
  have hn : net B w i = net B (w.take k) i + net B (w.drop k) i := by
    simp [net,← Pi.add_apply,← List.sum_append]
  linarith only [hn,hh,show 0 ≤ state B x (w.take k) i from state_nn _ hB hx i]

omit [Fintype ι] in
theorem state_alternative (hB : 0 < B) (i : ι) :
    state B x w i ≤ x i + net B w i ∨
    ∃ k ≤ w.length, state B x w i ≤ net B w i - net B (w.take k) i + B⁻¹ := by
  induction w generalizing x with
  | nil => simp [state,net]
  | cons a w ih =>
    have he : net B (a::w) i = attempted B a i + net B w i := rfl
    have hh : state B x (a::w) i = state B (advance B x a) w i := rfl
    rw [he,hh]
    rcases ih (x:=advance B x a) with h|⟨k,hk,h⟩
    · rcases (advance_bounds (x:=x) hB a i).2 with e|e
      · exact Or.inl (by linarith only [h,e])
      · refine Or.inr ⟨1,by simp,?_⟩
        rw [show net B ((a::w).take 1) i = attempted B a i by simp [net]]
        linarith only [h,e]
    · refine Or.inr ⟨k+1,by simpa using hk,?_⟩
      rw [show net B ((a::w).take (k+1)) i = attempted B a i + net B (w.take k) i from rfl]
      linarith only [h]



end RenewableSelfRevision.TraceWalk
