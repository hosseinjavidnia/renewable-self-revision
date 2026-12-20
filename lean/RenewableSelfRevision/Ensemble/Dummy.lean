import RenewableSelfRevision.Ensemble.Force

open Real Finset Set
noncomputable section
namespace RenewableSelfRevision.Ensemble.Grip

/- History and both copies of the physical state may be carried in I.
V denotes the discrepancy branch, S the mass on which the copies
continue together. All other outcomes are absorbed in c. -/
variable {I : Type*} [Fintype I] (S V : ℕ → I → I → ℝ)
  (c : ℕ → I → ℝ)

def coupled (X : ℕ → I → ℝ) : ℕ → I → ℝ
  | 0, _ => 1
  | n+1, i => c n i + ∑ j, (S n i j * coupled X n j + V n i j * X n j)

def gain (X Y : ℕ → I → ℝ) : ℕ → I → Prop
  | 0, _ => False
  | n+1, i => ∃ j, (0 < S n i j ∧ gain X Y n j) ∨ (0 < V n i j ∧ X n j < Y n j)

theorem discrepancy (X Y : ℕ → I → ℝ)
    (hs : ∀ n i j, 0 ≤ S n i j) (hv : ∀ n i j, 0 ≤ V n i j)
    (hxy : ∀ n i, X n i ≤ Y n i) (n : ℕ) (i : I) :
    coupled S V c X n i ≤ coupled S V c Y n i ∧
    (gain S V X Y n i → coupled S V c X n i < coupled S V c Y n i) := by
  induction n generalizing i with
  | zero => simp [coupled,gain]
  | succ n ih =>
    have he (j : I) := add_le_add (mul_le_mul_of_nonneg_left (ih j).1 (hs n i j))
      (mul_le_mul_of_nonneg_left (hxy n j) (hv n i j))
    rw [coupled,coupled,gain]
    refine ⟨add_le_add_left (sum_le_sum (fun j _ => he j)) _,?_⟩
    rintro ⟨j,h⟩
    apply add_lt_add_left
    refine sum_lt_sum (fun j _ => he j) ⟨j,mem_univ _,?_⟩
    rcases h with ⟨h,h'⟩|⟨h,h'⟩
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ((ih j).2 h') h)
        (mul_le_mul_of_nonneg_left (hxy n j) (hv n i j))
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (ih j).1 (hs n i j))
      (mul_lt_mul_of_pos_left h' h)

theorem bypass {b : ℝ} (hb : 0 ≤ b) (A : ℕ → I → ℝ) (ha : ∀ i, 1 ≤ A 0 i)
    (hs : ∀ n i j, 0 ≤ S n i j) (hk : ∀ n i, b ≤ ∑ j, S n i j)
    (h : ∀ n i, ∑ j, S n i j * A n j ≤ A (n+1) i) (n : ℕ) (i : I) :
    b^n ≤ A n i := by
  induction n generalizing i with
  | zero => simpa using ha i
  | succ n ih =>
    rw [pow_succ']
    apply le_trans (mul_le_mul_of_nonneg_right (hk n i) (pow_nonneg hb n))
    rw [sum_mul]
    exact (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (ih j) (hs n i j))).trans (h n i)

theorem work_needed {J : Type*} {b B L D κ c : ℝ} (hk : 0 < κ) (hc : 0 < c)
    (hb : 0 ≤ b) (hb' : b ≤ B) (hl : B < L) (hd : L < D)
    (active disabled : ℕ → ℝ) (ha : active 0 ≤ 1) (hd' : disabled 0 ≤ 0)
    (hw : ∀ n, disabled (n+1) ≤ b * disabled n + active n)
    (Z : J → ℝ)
    (hrows : ∀ r ∈ Ioo B L, (∀ j, ceiling B D (1-exp (-(κ*Z j))) ≤ r) →
      ∀ n, active (n+1) ≤ r * active n)
    (rate : ∀ r ∈ Ioo B L, ∀ C > (0:ℝ), ∃ n, C*r^n < active n + disabled n)
    {a : ℝ} (ha' : a < price c κ B D L) :
    ∃ j, a < c*Z j := by
  refine arbitrarily_close hk hc hl hd Z ?_ ha'
  intro r hr
  by_contra! h
  have he := hb'.trans_lt hr.1
  obtain ⟨n,hn⟩ := rate r hr (1+(r-b)⁻¹) (by have := sub_pos.mpr he; positivity)
  exact hn.not_ge (exits hb he active disabled ha hd' (hrows r hr (fun j => (h j).le)) hw n).2.2
end RenewableSelfRevision.Ensemble.Grip
