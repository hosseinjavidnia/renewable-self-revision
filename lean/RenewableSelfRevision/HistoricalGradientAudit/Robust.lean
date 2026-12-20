import RenewableSelfRevision.HistoricalGradientAudit.Stocks

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit
open HistoricalDynamics

variable {cap toll g μ : ℝ} {H : ℕ} {fee x : ℕ → ℕ → ℝ} {d : ℕ → ℝ}

theorem robustFill {n : ℕ} (h : x n 0 = cap-d n)
    (hx : ∀ i<H, min cap (x n i + g - fee n i) ≤ x n (i+1))
    (hf : ∀ i<H, fee n i ≤ μ) :
    ∀ i ≤ H, fill cap (g-μ) (cap-d n) i ≤ x n i := by
  intro i hi
  induction i with
  | zero => exact h.ge
  | succ i ih =>
    rw [fill]
    apply le_trans _ (hx i hi)
    exact min_le_min le_rfl (by linarith [hf i hi,ih (by omega)])

theorem robustEpochs (hnet : 0 ≤ g-μ) (hr : toll ≤ H*(g-μ))
    (hd : ∀ n, 0 ≤ d n ∧ d n ≤ toll)
    (h0 : x 0 0 = cap-d 0) (h1 : ∀ n, x (n+1) 0 = x n H-d (n+1))
    (hx : ∀ n, ∀ i<H, min cap (x n i + g - fee n i) ≤ x n (i+1))
    (hf : ∀ n, ∀ i<H, fee n i ≤ μ) (hc : ∀ n, x n H ≤ cap) :
    ∀ n, x n H = cap ∧ ∀ i≤H, cap-toll ≤ x n i := by
  have aux (n : ℕ) (hn : x n 0 = cap-d n) :
      x n H = cap ∧ ∀ i≤H, cap-toll ≤ x n i := by
    have hu := robustFill hn (hx n) (hf n)
    have h := hd n
    have hb : cap-d n ≤ cap := sub_le_self _ h.1
    constructor
    · have hp := hu H le_rfl
      rw [fillExact hb hnet,min_eq_left (by linarith [h.2])] at hp
      exact le_antisymm (hc n) hp
    intro i hi
    exact (sub_le_sub_left h.2 _).trans ((fillGuard hb hnet i).trans (hu i hi))
  intro n
  induction n with
  | zero => exact aux _ h0
  | succ n ih => exact aux _ (by rw [h1,ih.1])

theorem runningFee (hnet : 0 ≤ g-μ) (hr : toll ≤ H*(g-μ)) (hs : μ + toll < cap)
    (hd : ∀ n, 0 ≤ d n ∧ d n ≤ toll)
    (h0 : x 0 0 = cap-d 0) (h1 : ∀ n, x (n+1) 0 = x n H-d (n+1))
    (hx : ∀ n, ∀ i<H, min cap (x n i + g - fee n i) ≤ x n (i+1))
    (hf : ∀ n, ∀ i<H, fee n i ≤ μ) (hc : ∀ n, x n H ≤ cap) :
    ∀ n, ∀ i<H, fee n i < x n i := by
  intro n i hi
  exact (hf n i hi).trans_lt ((lt_sub_iff_add_lt.mpr hs).trans_le
    ((robustEpochs hnet hr hd h0 h1 hx hf hc n).2 i hi.le))

end RenewableSelfRevision.HistoricalGradientAudit
