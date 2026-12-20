import RenewableSelfRevision.Reversal.Entropy

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset

/-- A resolved microscopic path. Each edge has a common forward and
reversed waiting factor e^{-H}, a reciprocal pair of positive weights
k and l, and its own signed work debit. Terminal waiting intervals can
be inserted without a state change. -/
inductive Chain {S : Type*} (θ : ℝ) (φ : S → ℝ) :
    S → S → List ℝ → ℝ → ℝ → Prop
  | done (i) : Chain θ φ i i [] 1 1
  | wait {i j w p q} (H : ℝ) (h : Chain θ φ i j w p q) :
      Chain θ φ i j w (exp (-H)*p) (q*exp (-H))
  | stroke {i j z w p q k l W} (H : ℝ) (hk : 0 < k) (hl : 0 < l)
      (hs : log (k/l) = W/θ + φ i - φ j)
      (h : Chain θ φ j z w p q) :
      Chain θ φ i z (W::w) (exp (-H)*k*p) (q*l*exp (-H))

variable {S A : Type*} {θ p q : ℝ} {φ : S → ℝ} {i j : S} {w : List ℝ}

theorem Chain.resolved (h : Chain θ φ i j w p q) :
    0 < p ∧ 0 < q ∧ log (p/q) = w.sum/θ + φ i - φ j := by
  induction h with
  | done => exact ⟨one_pos,one_pos,by simp⟩
  | @wait i j w p q H h ih =>
    obtain ⟨hp,hq,he⟩ := ih
    refine ⟨mul_pos (exp_pos _) hp,mul_pos hq (exp_pos _),?_⟩
    rw [mul_comm q,mul_div_mul_left _ _ (exp_pos _).ne',he]
  | @stroke i j z w p q k l W H hk hl hs h ih =>
    obtain ⟨hp,hq,he⟩ := ih
    have hu := mul_pos (exp_pos (-H)) hk
    have hv := mul_pos hq hl
    refine ⟨mul_pos hu hp,mul_pos hv (exp_pos _),?_⟩
    rw [log_div (mul_pos hu hp).ne' (mul_pos hv (exp_pos _)).ne',
      log_mul hu.ne' hp.ne',log_mul hv.ne' (exp_pos _).ne',
      log_mul (exp_pos _).ne' hk.ne',log_mul hq.ne' hl.ne',List.sum_cons,add_div]
    rw [log_div hk.ne' hl.ne'] at hs
    rw [log_div hp.ne' hq.ne'] at he
    linarith

theorem merge {I : Type*} [Fintype I] [Nonempty I] {p q : I → ℝ}
    (h : ∀ i, 0 < q i) {c : ℝ} (he : ∀ i, log (p i / q i) = c)
    (hp : ∀ i, 0 < p i) :
    log ((∑ i, p i)/(∑ i, q i)) = c := by
  have hh (i : I) : p i = exp c*q i :=
    (div_eq_iff (h i).ne').mp ((exp_log (div_pos (hp i) (h i))).symm.trans (congrArg exp (he i)))
  simp only [hh,←mul_sum,mul_div_cancel_right₀ _ (sum_pos (fun i _ => h i) univ_nonempty).ne',log_exp]

variable [Fintype A] {M N : Perron.Block S A}

def Match.from_steps (r : Match M N) (ht : 0 < θ) (φ : S → ℝ) (w : S → A → List ℝ)
    (h : ∀ i a, 0 < M.p i a → Chain θ φ i (M.dest i a) (w i a)
      (M.p i a) (N.p (r.rev (i,a)).1 (r.rev (i,a)).2)) :
    Calibrated M N θ (fun i a => (w i a).sum) where
  toMatch := r
  positive := ht
  potential := φ
  ratio i a ha := (h i a ha).resolved.2.2

end RenewableSelfRevision.Reversal
