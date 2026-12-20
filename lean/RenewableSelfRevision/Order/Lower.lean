import RenewableSelfRevision.Order.Physical

/-!
# An inverse-square upper bound for the cost

The return constant and the aspect ratio are fixed before the capacity.
The history length threshold may depend on the empirical tolerance.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law MeasureTheory Filter Set Topology Reserve Real
open scoped Classical

variable {B C c d K γ p : ℝ} {n : ℕ}

theorem scale_fit (hk : 0 < K) (hγ : 0 < γ) (hd : (2*K*(1+c)+6*K)/γ ≤ d)
    (hC : 1 ≤ C) (he : d*C = B) :
    2*(K*((1+c)*C) + 3*K) ≤ B*γ := by
  rw [← he]
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hγ).mp hd) (zero_le_one.trans hC)
  nlinarith only [h, mul_le_mul_of_nonneg_left hC hk.le]

theorem horizon_large (hC : 2 ≤ C) :
    C^2 ≤ 2*(horizon 1 C:ℝ) ∧ 0 < horizon 1 C := by
  have hh : C^2 < (horizon 1 C:ℝ) + 1 := by simpa [horizon] using Nat.lt_floor_add_one (C^2)
  have he : (0:ℝ) < horizon 1 C := by nlinarith
  exact ⟨by nlinarith, by exact_mod_cast he⟩

theorem lower_scale (hB : 0 < B) (hC : 2 ≤ C) (he : d*C = B)
    (hp : 0 < p) (hp' : p < 1) (hn : horizon 1 C ≤ n) :
    exp (n * (-((-4*log p)*d^2) / B^2)) ≤ p ^ Lower.count (horizon 1 C) n := by
  let k := Lower.count (horizon 1 C) n
  have hk : (k : ℝ) * horizon 1 C ≤ (n:ℝ)+n := by
    exact_mod_cast (Lower.count_le (horizon 1 C) n).trans (Nat.add_le_add_left hn n)
  have hh : (k : ℝ) * C^2 ≤ 4*n := by
    linarith only [hk, mul_le_mul_of_nonneg_left (horizon_large hC).1 (Nat.cast_nonneg k)]
  rw [← Real.le_log_iff_exp_le (pow_pos hp _),log_pow,← mul_div_assoc]
  apply (div_le_iff₀ (sq_pos_of_pos hB)).mpr
  rw [← he, mul_pow]
  have hc := mul_le_mul_of_nonpos_right hh (Real.log_neg hp hp').le
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg d)]

variable {S A E κ ι V : Type*} [Fintype S] [Fintype A] [Fintype κ] [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : Law S A) (o : S) (Y : S → A → E)
    (L : κ → S → A → List ℝ) (P : E →L[ℝ] V)
    (R : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
    {F : ℝ → ℝ → S → List A → Prop}

/-- The event may also impose an empirical tolerance on any linear observation
of the original accumulated vector. No positive variance assumption is needed
for this direction. -/
theorem inverse_lower
    (hy : Q.center o (Q.row Y) = 0)
    (hl : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hγ : 0 < γ) (hg : γ ≤ 1)
    (hf : ∀ᶠ B in atTop, Lower.sufficient Q Y L P R (box ι γ) F B B) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ B in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i,
      exp (n * (-b / B^2)) ≤ Q.probability n i (F B ε i) := by
  obtain ⟨K,hK⟩ := Q.finite_channels o Y R ℓ
  obtain ⟨c,p,hc,hp,hp',h⟩ := uniform_block Q o L (Q.correct_centered o hy) hK.line hl
  let d := max 1 ((2*K*(1+c)+6*K)/γ)
  have hd₁ : 1 ≤ d := le_max_left _ _
  have hd : 0 < d := zero_lt_one.trans_le hd₁
  have ht := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).atTop_div_const hd
  refine ⟨(-4*log p)*d^2,mul_pos (mul_pos_of_neg_of_neg (by norm_num) (log_neg hp hp'))
    (sq_pos_of_pos hd),?_⟩
  filter_upwards [ht.eventually h, ht.eventually (Q.checks_restore L),
    ht.eventually (eventually_ge_atTop (2:ℝ)), hf, eventually_gt_atTop (0:ℝ)] with B hb hs hh hf' hB
  let C := B/d
  have hC : 2 ≤ C := hh
  have hC₀ : 0 < C := by linarith
  have hCB : C ≤ B := div_le_self hB.le hd₁
  have hBC : d*C = B := mul_div_cancel₀ _ hd.ne'
  have hfit := scale_fit hK.pos hγ (le_max_right 1 ((2*K*(1+c)+6*K)/γ))
    (by linarith : 1 ≤ C) hBC
  intro ε hε
  filter_upwards [eventually_ge_atTop (horizon 1 C),
    retained_to_test Q L R ℓ o Y P hK he hB hC₀ hc hg hfit hf' hε] with n hn htest
  intro i
  exact (lower_scale hB hC hBC hp hp' hn).trans ((retained_horizon Q L o hB hC₀ hc hp hb
    (hs B hCB) _ _ (Lower.count_ge (horizon_large hC).2 n) i).trans (htest i))

end RenewableSelfRevision.Order
