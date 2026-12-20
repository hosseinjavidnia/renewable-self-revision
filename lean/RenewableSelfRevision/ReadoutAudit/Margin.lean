import RenewableSelfRevision.Ensemble.Bearing

open Set Real Matrix Finset RenewableSelfRevision.Ensemble RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.ReadoutAudit

variable {K : Matrix Bool Bool ℝ} {a r : ℝ} {v : Bool → ℝ}

theorem ratio (ha : 0 < a) (hk : ∀ i j, a ≤ K i j)
    (hp : ∀ i, 0 < v i) (hs : r ≤ 1) (he : K *ᵥ v = r • v) (i j : Bool) :
    a * v j ≤ v i := by
  calc
    _ ≤ K i j * v j := mul_le_mul_of_nonneg_right (hk _ _) (hp _).le
    _ ≤ (K *ᵥ v) i := single_le_sum (f:=fun k => K i k * v k)
      (fun k _ => mul_nonneg (ha.le.trans (hk _ _)) (hp _).le) (mem_univ _)
    _ = r*v i := by rw [he];rfl
    _ ≤ v i := mul_le_of_le_one_left (hp _).le hs

theorem bounds (ha : 0 < a) (hk : ∀ i j, a ≤ K i j)
    (hs : rho K ≤ 1) (n : ℕ) (i : Bool) :
    a * rho K^n ≤ ((K^n) *ᵥ 1) i ∧ ((K^n) *ᵥ 1) i ≤ a⁻¹ * rho K^n := by
  have hn : NN K := fun i j => ha.le.trans (hk i j)
  obtain ⟨v,_,hp,_,he,_⟩ := irreducible hn (fun i j => .single (ha.trans_le (hk i j)))
  have h := ratio ha hk hp hs he
  have h₁ := monotone_vec (pow_nn hn n) (show a • v ≤ v i • (1:Bool → ℝ)
    from fun j => by simpa using h i j) i
  have h₂ := monotone_vec (pow_nn hn n) (show (a*v i) • (1:Bool → ℝ) ≤ v
    from fun j => by simpa using h j i) i
  simp only [mulVec_smul,eigen_power he,Pi.smul_apply,smul_eq_mul] at h₁ h₂
  constructor
  · apply le_of_mul_le_mul_right _ (hp i)
    linarith
  rw [le_inv_mul_iff₀ ha]
  apply le_of_mul_le_mul_right _ (hp i)
  linarith

/-- A common positive margin controls the ratio of weighted roots.
The estimate uses the original right vector and the discounted left one. -/
theorem drop (c : Drive) (ha : 0 < a)
    (hk : ∀ i j, a ≤ c.tilt 1 i j)
    (hz : ∀ i j, a ≤ c.tilt (1/2) i j)
    (hm : a ≤ c.flip*c.q/2) :
    rho (c.tilt (1/2)) ≤ (1-a^3/2)*c.rate := by
  let W := c.tilt (1/2)
  have he := c.drops (z:=1/2) (by norm_num)
  have hr : rho W ≤ 1 := (he.trans c.gap.2).le
  obtain ⟨v,_,hp,_,hv,_⟩ := irreducible (c.nn zero_le_one) (c.access zero_le_one)
  obtain ⟨_,l,_,hl,_,hw⟩ := irreducible (c.nn (z:=1/2) (by norm_num))
      (c.access (z:=1/2) (by norm_num))
  rw [c.identity] at hv
  have hx := ratio ha hk hp c.gap.2.le hv
  have hy := ratio (K:=Wᵀ) ha (fun i j => hz j i) hl hr (by rw [mulVec_transpose];exact hw)
  have hmul (j : Bool) : a^3*(l j*v j) ≤ c.flip*c.q/2*(l true*v true) := by
    have hg := mul_le_mul (hy true j) (hx true j)
      (mul_nonneg ha.le (hp _).le) (hl _).le
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_left hg ha.le])
      (mul_le_mul_of_nonneg_right hm (mul_nonneg (hl _).le (hp _).le))
  have hd : a^3 * (l ⬝ᵥ v) ≤ 2*(c.flip*c.q/2*(l true*v true)) := by
    simp [dotProduct]
    linarith only [hmul false,hmul true]
  have hdiff : (c.rate-rho W)*(l ⬝ᵥ v) = c.flip*c.q/2*(l true*v true) := by
    have h₁ : l ⬝ᵥ (c.tilt 1 *ᵥ v) = c.rate * (l ⬝ᵥ v) := by
      rw [hv,dotProduct_smul,smul_eq_mul]
    have h₂ : l ⬝ᵥ (W *ᵥ v) = rho W * (l ⬝ᵥ v) := by
      rw [dotProduct_mulVec,hw,smul_dotProduct,smul_eq_mul]
    rw [sub_mul,←h₁,←h₂]
    simp [W,mulVec,dotProduct,Drive.tilt]
    ring
  have hpos : 0 < l ⬝ᵥ v := sum_pos (fun i _ => mul_pos (hl _) (hp _)) univ_nonempty
  have h : a^3/2 ≤ c.rate-rho W := by
    apply le_of_mul_le_mul_right _ hpos
    linarith only [hd,hdiff]
  change rho W ≤ _
  linarith [mul_nonneg (show 0 ≤ a^3 by positivity) (sub_nonneg.mpr c.gap.2.le)]

end RenewableSelfRevision.ReadoutAudit
