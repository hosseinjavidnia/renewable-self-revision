import RenewableSelfRevision.Upper.Multiply
import RenewableSelfRevision.Upper.Transfer

/-! Perron factor and current tolerance at the original history scale.
The single bounded endpoint correction is made globally. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov Markov.Law Finset
open scoped Classical
variable {S A E : Type*} [Fintype A] (Q : Law S A)

def mass (p : S → List A → ℝ) (i : S) (F : List A → Prop) (n : ℕ) :=
  ∑ w ∈ histories A n, if F w then p i w else 0

def Factor (p : S → List A → ℝ) (F : ℝ → ℝ → S → List A → Prop)
    (base C K : ℝ) : Prop :=
  ∀ B ε : ℝ, 0 < B → 0 < ε → ∀ i w, F B ε i w →
    p i w ≤ Real.exp (w.length * (base + C*ε) + K) * Q.weightPath i w

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o : S) (Y : S → A → E) (g : E →L[ℝ] ℝ)

/-- Only the lower side of the price is needed in the upper bound. -/
def Current (F : ℝ → ℝ → S → List A → Prop) (D : ℝ) : Prop :=
  ∀ B ε : ℝ, 0 < B → 0 < ε → ∀ i w, Q.admissible i w → F B ε i w →
    -(D*ε*w.length) ≤ g (Q.accumulated Y i w)

def score (B : ℝ) (i : S) (w : List A) := B⁻¹ * g (Q.accumulated Y i w)

theorem score_append (B : ℝ) (i : S) (u v : List A) :
    score Q Y g B i (u++v) =
      score Q Y g B i u + score Q Y g B (Q.last i u) v := by
  rw [score,Law.accumulated_append,map_add,mul_add]
  rfl

variable [Fintype S]
def charge := ∑ i, |g (Q.corrector o (Q.row Y) i)|

theorem charge_bound (i : S) : |g (Q.corrector o (Q.row Y) i)| ≤ charge Q o Y g :=
  single_le_sum (f:=fun i => |g (Q.corrector o (Q.row Y) i)|)
    (fun _ _ => abs_nonneg _) (mem_univ i)

theorem score_lower {B : ℝ} (hb : 0 < B) (i : S) (w : List A) {r : ℝ}
    (h : -r ≤ g (Q.accumulated Y i w)) :
    -(B⁻¹ * (r + 2 * charge Q o Y g)) ≤ score Q (Q.correct o Y) g B i w := by
  rw [score,Law.telescope,map_sub,map_add,← mul_neg]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hb).le
  linarith [h,(abs_le.mp (charge_bound Q o Y g (Q.last i w))).1,
    (abs_le.mp (charge_bound Q o Y g i)).2]

def admitted (Q : Law S A) (i : S) (F : List A → Prop) (n : ℕ) (w : List A) :=
  Q.admissible i w ∧ F w ∧ w.length = n

theorem priced_mass {p : S → List A → ℝ} {F : ℝ → ℝ → S → List A → Prop}
    {base C K D B ε : ℝ} (hp : Factor Q p F base C K) (hm : Current Q Y g F D)
    (hb : 0 < B) (he : 0 < ε) (n : ℕ) (i : S) :
    mass p i (F B ε i) n ≤
      Real.exp (n * (base + C*ε) + K + B⁻¹ * (D*ε*n + 2 * charge Q o Y g)) *
        Q.expect n i (pay (score Q (Q.correct o Y) g B) i (admitted Q i (F B ε i) n)) := by
  unfold mass Law.expect
  rw [mul_sum]
  apply sum_le_sum
  intro w hw
  have hn := (mem_histories ..).mp hw
  rw [smul_eq_mul]
  by_cases hf : F B ε i w
  · have e := hp B ε hb he i w hf
    rw [hn] at e
    rw [if_pos hf]
    refine e.trans ?_
    by_cases ha : Q.admissible i w
    · have h := score_lower Q o Y g hb i w (hm B ε hb he i w ha hf)
      rw [hn] at h
      rw [pay,if_pos (show admitted Q i (F B ε i) n w from ⟨ha,hf,hn⟩),
        mul_comm (Q.weightPath i w), ← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (Q.weightPath_nn i w)
    · have hz := le_antisymm (le_of_not_gt (mt (Q.weightPath_pos i w).mp ha)) (Q.weightPath_nn i w)
      simp [hz]
  · simp [pay,admitted,hf]

theorem finite_upper {p : S → List A → ℝ} {F : ℝ → ℝ → S → List A → Prop}
    {base C K D B a : ℝ} (hp : Factor Q p F base C K) (hm : Current Q Y g F D)
    (hb : 0 < B) {N : ℕ} (hn : 0 < N) (H : S → List A → Prop)
    (hblock : ∀ i, Q.expect N i (pay (score Q (Q.correct o Y) g B) i (H i))
      ≤ Real.exp (N*a))
    (hinc : ∀ ε : ℝ, 0 < ε → ∀ i u v w, v.length = N →
      Q.admissible i (u++v++w) → F B ε i (u++v++w) → H (Q.last i u) v) :
    ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∀ n i, mass p i (F B ε i) n ≤
      Real.exp (n * (base + a + (C + B⁻¹ * D)*ε) + L) := by
  obtain ⟨R,hR⟩ := normalize_blocks Q _ (score_append Q (Q.correct o Y) g B) hn H hblock
  refine ⟨K+B⁻¹*(2*charge Q o Y g)+R,?_⟩
  intro ε he n i
  have hf : containsBlocks Q N H i (admitted Q i (F B ε i) n) :=
    fun u v w len h => hinc ε he i u v w len h.1 h.2.1
  refine le_trans (priced_mass Q o Y g hp hm hb he n i) ?_
  refine le_trans (mul_le_mul_of_nonneg_left (hR n i _ hf) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

end RenewableSelfRevision.Upper
