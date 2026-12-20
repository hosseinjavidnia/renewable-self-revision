import RenewableSelfRevision.Markov.Limit
import RenewableSelfRevision.Markov.Moments

/-! Identification of the iterated characteristic kernel with the probability
law of the original finite sequences. No conditioning on the endpoint mode. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset Filter Topology
open scoped InnerProductSpace
variable {S A E ι : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Law S A) (M : S → A → E)

theorem phase_add (t x y : ℝ) : phase t (x+y) = phase t x * phase t y := by
  simp only [phase,Complex.ofReal_add,add_mul,mul_add,Complex.exp_add]

theorem expect_phase (t : ℝ) (x : E) (n : ℕ) (g : S → ℂ) (i : S) :
    Q.expect n i (fun w => phase t ⟪Q.accumulated M i w,x⟫_ℝ * g (Q.last i w)) =
       (Q.twist (project M x) t)^[n] g i := by
  induction n generalizing i with
  | zero => simp [expect_zero,accumulated,phase,last]
  | succ n ih =>
    rw [expect_succ,Function.iterate_succ_apply',twist]
    apply sum_congr rfl
    intro a _
    rw [← ih]
    simp only [project,accumulated,last,inner_add_left,phase_add,expect,Complex.real_smul,
      mul_sum, mul_assoc]
    refine sum_congr rfl fun w _ => ?_
    ring

def steps (j : ι) (w : List ((ι → ℕ) × E × ℝ)) := (w.map (fun p => p.1 j)).sum

def score (j : ι) : List ((ι → ℕ) × E × ℝ) → S → List A → ℝ
  | [], _, _ => 0
  | (n,x,_)::w, i, v =>
    ⟪Q.accumulated M i (v.take (n j)),x⟫_ℝ +
    score j w (Q.last i (v.take (n j))) (v.drop (n j))

theorem expect_joint (t : ℝ) (j : ι) (w : List ((ι → ℕ) × E × ℝ)) (i : S) :
    Q.expect (steps j w) i (fun v => phase t (Q.score M j w i v)) =
      Q.joint M t w j i := by
  induction w generalizing i with
  | nil => simp [steps,expect_zero,score,joint,phase]
  | cons p w ih =>
    obtain ⟨n,x,T⟩ := p
    have e : steps j ((n,x,T)::w) = n j + steps j w := rfl
    rw [e,expect_split,joint,← expect_phase]
    refine Q.expect_congr fun v hv _ => ?_
    rw [← ih]
    have eq (a : List A) : Q.score M j ((n,x,T)::w) i (v++a) =
        ⟪Q.accumulated M i v,x⟫_ℝ + Q.score M j w (Q.last i v) a := by
      rw [score, ← hv,List.take_left,List.drop_left]
    simp only [eq,phase_add,expect,Complex.real_smul,mul_sum]
    exact sum_congr rfl fun a _ => by ring

variable [Fintype S] (o : S)
include o in
theorem finite_blocks {l : Filter ι} {t : ι → ℝ}
    (hm : ∀ i, Q.row M i = 0) (ht : Tendsto t l (𝓝[>] 0))
    (w : List ((ι → ℕ) × E × ℝ))
    (htime : ∀ p ∈ w, Tendsto (fun j => (p.1 j:ℝ)*(t j)^2) l (𝓝 p.2.2)) (i : S) :
    Tendsto (fun j => Q.expect (steps j w) i (fun v => phase (t j) (Q.score M j w i v)))
      l (𝓝 (Real.exp (Q.exponent o M w):ℂ)) := by
  simp only [expect_joint]
  exact Q.joint_limit o hm ht w htime i

end RenewableSelfRevision.Markov.Law
