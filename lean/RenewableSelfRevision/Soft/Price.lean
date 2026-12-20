import RenewableSelfRevision.Soft.Close

noncomputable section
namespace RenewableSelfRevision.Soft
open Filter Finset Topology Markov Markov.Law Real Reserve Coefficient Joint Upper
open scoped Classical
variable {S A X ι E : Type*} [Fintype A] [Fintype S] [Fintype ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (ℓ : ι → E →L[ℝ] ℝ) (g : E →L[ℝ] ℝ)
  {G : Set (ι → ℝ)} {γ B K C e ρ q p : ℝ} {M n : ℕ}

def marks (g : E →L[ℝ] ℝ) (Y : S → A → E) := fun i a => g (Y i a)
def correction (B : ℝ) := exp (B⁻¹ * (2 * charge Q o Y g))

theorem correction_limit :
    Tendsto (correction Q o Y g) atTop (𝓝 1) := by
  simpa only [zero_mul,Real.exp_zero] using
    (tendsto_inv_atTop_zero.mul_const (2 * charge Q o Y g)).rexp

omit [Fintype ι] in
theorem charged {R : Rule S A X} {x : X → ι → ℝ}
    (hB : 0 < B) (hρ : 0 < ρ) (hd : ρ * exp (B⁻¹*((2*M+2:ℝ)*K)) ≤ q)
    (s : Rules Q R G ((1+e)*B) K (lines ℓ Y) (marks g Y) x)
    {i : S} {z : X} {w : List A} {r : ℝ} {k : ℕ} (h : Extension Q R M n i z w r k) :
    ρ^k*exp (B⁻¹*r) ≤ correction Q o Y g B *
      (q^k * exp (score Q (Q.correct o Y) g B i (w.take n))) := by
  have hh := s.first_score h
  unfold marks at hh
  rw [Q.read_total Y g (fun _ _ => rfl)] at hh
  have hl : r ≤ g (Q.accumulated (Q.correct o Y) i (w.take n)) +
      2*charge Q o Y g + (2*M+2:ℝ)*K*k := by
    rw [telescope,map_sub,map_add]
    linarith only [hh,(abs_le.mp (charge_bound Q o Y g i)).2,
      (abs_le.mp (charge_bound Q o Y g (Q.last i (w.take n)))).1]
  have hw := pow_le_pow_left₀ (mul_pos hρ (exp_pos _)).le hd k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw (exp_pos _).le) (exp_pos _).le)
  rw [mul_pow,← Real.exp_nat_mul,correction,Upper.score,
    show ∀ a b c d : ℝ, a * (b*c*d) = b * (a*c*d) by intros; ring,
    ← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left hl (inv_pos.mpr hB).le])) (pow_pos hρ _).le

theorem discount_absorb (ρ q K : ℝ) (M : ℕ) (h : ρ < q) :
    ∀ᶠ B : ℝ in atTop, ρ * exp (B⁻¹*((2*M+2:ℝ)*K)) ≤ q := by
  have hl := ((tendsto_inv_atTop_zero.mul_const ((2*M+2:ℝ)*K)).rexp.const_mul ρ)
  rw [zero_mul,exp_zero,mul_one] at hl
  exact (hl.eventually_lt_const h).mono fun _ he => he.le

theorem prefix_comparison {R : Rule S A X} {x : X → ι → ℝ}
    (hg : Geometry G γ) (hB : 0 < B) (he : 0 ≤ e)
    (hk : Q.Bounds o Y (single (lines ℓ Y)) ℓ C)
    (hp : 0 ≤ p) (hρ : 0 < ρ) (hq : 0 < q) (hq' : q < 1)
    (hb : ∀ i j, p ≤ (1-miss Q j M i)*ρ)
    (hd : ρ * exp (B⁻¹*((2*M+2:ℝ)*K)) ≤ q)
    (s : Rules Q R G ((1+e)*B) K (lines ℓ Y) (marks g Y) x)
    (L : ℕ) (T : ℝ) {i : S} {z : X} {v : ℝ} (h : valid Q R p B⁻¹ n i z v) :
    v ≤ correction Q o Y g B *
      (Q.expect n i (pay (score Q (Q.correct o Y) g B) i
        (fun w => (error K C M L e B,Q.scaledPath (Q.correct o Y) i T B w) ∈
          relaxed T G (ContinuousLinearMap.pi ℓ))) +
       q^L * Q.expect n i (fun w => exp (score Q (Q.correct o Y) g B i w))) := by
  let c := score Q (Q.correct o Y) g B
  let A (w : List A) := (error K C M L e B,Q.scaledPath (Q.correct o Y) i T B w) ∈
          relaxed T G (ContinuousLinearMap.pi ℓ)
  let F (w : List _) := correction Q o Y g B * (pay c i A w + q^L*exp (c i w))
  have hc : 0 < correction Q o Y g B := exp_pos _
  have hf (w) : 0 ≤ F w := by unfold F pay; split <;> positivity
  have step (w t k) (h' : Extension Q R M n i z w t k) :
      ρ^k*exp (B⁻¹*t) ≤ F (w.take n) := by
    refine (charged Q o Y ℓ g hB hρ hd s h').trans
      (mul_le_mul_of_nonneg_left ?_ hc.le)
    by_cases hle : k ≤ L
    · have ha : A (w.take n) := member Q o Y ℓ hg hB he hk s T h' hle
      rw [pay,if_pos ha]
      exact (mul_le_of_le_one_left (exp_pos _).le (pow_le_one₀ hq.le hq'.le)).trans
        (le_add_of_nonneg_right (by positivity))
    have hu := pow_le_pow_of_le_one hq.le hq'.le (le_of_not_ge hle)
    have hnn : 0 ≤ pay c i A (w.take n) := by unfold pay; split <;> positivity
    exact (mul_le_mul_of_nonneg_right hu (exp_pos _).le).trans (le_add_of_nonneg_left hnn)
  have hc' := compare Q R s.base hp hρ hb h (n+n*M) (by nlinarith)
    (fun w => F (w.take n)) (fun w => hf _) (by
      intro w t k h' u _
      dsimp only
      rw [List.take_append_of_le_length (Extension.size Q R h').1]
      exact step w t k h')
  rw [Q.expect_prefix n (n*M) i F] at hc'
  unfold F at hc'
  rw [expect_mul_left,expect_add,expect_mul_left] at hc'
  exact hc'

end RenewableSelfRevision.Soft
