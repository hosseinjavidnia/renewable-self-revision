import RenewableSelfRevision.Certificates.Tilt

/-!
Cost bounds use the operational experiment and its physical mark count.
The complete event always uses the uniform denominator 4^t.
-/
noncomputable section
namespace RenewableSelfRevision.Certificates
open Finset RenewableSelfRevision.Triangle Real
open scoped Classical

def width (t : ℕ) (ε : ℝ) := (t:ℝ)*(2*ε)
def budget (b t : ℕ) (ε : ℝ) := b+⌊width t ε⌋₊
def physicalCost (b : ℕ) (d : Bool) (ε : ℝ) (t : ℕ) :=
  -log (mass (measured b d ε t) t) / (t:ℝ)

variable {b t : ℕ} {ε : ℝ}

theorem mass_le_one (b t : ℕ) (d : Bool) (ε : ℝ) :
    mass (measured b d ε t) t ≤ 1 := by
  have sub : measured b d ε t ⊆ words t :=
    (filter_subset _ _).trans (filter_subset _ _)
  have bd := card_le_card sub
  rw [words_card] at bd
  unfold mass
  rw [div_le_one (by positivity)]
  exact_mod_cast bd

theorem cost_nonneg {d : Bool} (h : 0 < mass (measured b d ε t) t) :
    0 ≤ physicalCost b d ε t :=
  div_nonneg (neg_nonneg.mpr (log_nonpos h.le (mass_le_one ..))) (by positivity)

theorem physical_A (C : Cert b 0) (hu : 1/2 ≤ C.u) (he : 0 ≤ ε)
    (even : ∃ m : ℕ, t = m+m) (hm : 0 < budget b t ε) (ht : budget b t ε < t) :
    0 < mass (measured b false ε t) t ∧
    max 0 (-log C.u - (log C.A + correction (budget b t ε) t) / (t:ℝ)) ≤
      physicalCost b false ε t ∧
    physicalCost b false ε t ≤ -log C.l - log C.B / (t:ℝ) := by
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast hm.trans ht
  have hw : 0 ≤ width t ε := by unfold width; positivity
  have eq : measured b false ε t = band b false t (width t ε) := physical_measured .. 
  have low : C.B * C.l^t ≤ mass (measured b false ε t) t := by
    rw [eq]
    obtain ⟨m,e⟩ := even
    rw [e] at hw ⊢
    exact lower_A C hw m
  have high : mass (measured b false ε t) t ≤
      C.A * C.u^t * exp (correction (budget b t ε) t) := by
    rw [eq]
    exact upper_A C hu hm ht
  have p := mul_pos C.Bpos (pow_pos C.l_pos t)
  have h := p.trans_le low
  have h₁ := log_le_log p low
  have h₂ := log_le_log h high
  rw [log_mul C.Bpos.ne' (pow_pos C.l_pos t).ne', log_pow] at h₁
  rw [log_mul (mul_pos C.Apos (pow_pos C.u_pos t)).ne' (exp_pos _).ne',
      log_exp, log_mul C.Apos.ne' (pow_pos C.u_pos t).ne', log_pow] at h₂
  refine ⟨h,max_le (cost_nonneg h) ?_,?_⟩
  · rw [physicalCost,le_div_iff₀ ht0,sub_mul,div_mul_cancel₀ _ ht0.ne']
    linarith only [h₂]
  · rw [physicalCost,div_le_iff₀ ht0,sub_mul,div_mul_cancel₀ _ ht0.ne']
    linarith only [h₁]

theorem physical_B (C : Cert b 1) (he : 0 ≤ ε)
    (four : ∃ k : ℕ, t = (k+k)+(k+k)) (ht : 0 < t) :
    0 < mass (measured b true ε t) t ∧
    max 0 (-log C.u - log C.A / (t:ℝ)) ≤ physicalCost b true ε t ∧
    physicalCost b true ε t ≤
      -log C.l + (log ((t:ℝ)/2 + 1) - 2*log C.B) / (t:ℝ) := by
  have ht0 : 0 < (t:ℝ) := by positivity
  have hw : 0 ≤ width t ε := by unfold width; positivity
  have eq : measured b true ε t = band b true t (width t ε) := physical_measured ..
  have low : C.B^2 * C.l^t / ((t:ℝ)/2+1) ≤ mass (measured b true ε t) t := by
    rw [eq]
    obtain ⟨k,e⟩ := four
    rw [e] at hw ⊢
    rw [show (((k+k)+(k+k):ℕ):ℝ)/2 = ((k+k:ℕ):ℝ) by push_cast; ring]
    exact lower_B C hw k
  have high : mass (measured b true ε t) t ≤ C.A * C.u^t := by
    rw [eq]
    exact upper_B C _ _
  have mid := mul_pos (pow_pos C.Bpos 2) (pow_pos C.l_pos t)
  have p := div_pos mid (by positivity : 0 < (t:ℝ)/2+1)
  have h := p.trans_le low
  have h₁ := log_le_log p low
  have h₂ := log_le_log h high
  rw [log_div mid.ne' (by positivity),log_mul (pow_pos C.Bpos 2).ne'
    (pow_pos C.l_pos t).ne',log_pow,log_pow] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [log_mul C.Apos.ne' (pow_pos C.u_pos t).ne', log_pow] at h₂
  refine ⟨h,max_le (cost_nonneg h) ?_,?_⟩
  · rw [physicalCost,le_div_iff₀ ht0,sub_mul,div_mul_cancel₀ _ ht0.ne']
    linarith only [h₂]
  · rw [physicalCost,div_le_iff₀ ht0,add_mul,div_mul_cancel₀ _ ht0.ne']
    linarith only [h₁]

theorem quotient_bounds {a₀ a a₁ b₀ b b₁ : ℝ}
    (la : 0 ≤ a₀) (ua : a₀ ≤ a) (va : a ≤ a₁)
    (lb : 0 < b₀) (ub : b₀ ≤ b) (vb : b ≤ b₁) :
    a₀ / b₁ ≤ a / b ∧ a / b ≤ a₁ / b₀ :=
  ⟨div_le_div₀ (la.trans ua) ua (lb.trans_le ub) vb,div_le_div₀ ((la.trans ua).trans va) va lb ub⟩

end RenewableSelfRevision.Certificates
