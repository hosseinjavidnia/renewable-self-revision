import RenewableSelfRevision.Formation.Prices

open Real Set
noncomputable section
namespace RenewableSelfRevision.Formation.Supply
variable (s : Supply)

/-- The production flag is not observed at the decision. Stock entering
the production lottery has already paid for the deployment. -/
def load (B : ℕ) (f : ℕ → ℝ) (k : ℕ) := (1-s.q)*f k + s.q*f (min B (k+1))

def step (B : ℕ) (f : ℕ → ℝ) (k : ℕ) :=
  if k = 0 then s.b * s.load B f k
  else s.a * s.load B f k + s.c * s.load B f (k-1)

theorem load_mono (B : ℕ) {f g : ℕ → ℝ} (h : ∀ i ≤ B, f i ≤ g i)
    {k : ℕ} (hk : k ≤ B) :
    s.load B f k ≤ s.load B g k :=
  add_le_add (mul_le_mul_of_nonneg_left (h _ hk) (sub_nonneg.mpr s.hq1.le))
    (mul_le_mul_of_nonneg_left (h _ (min_le_left _ _)) s.hq.le)

theorem load_nn (B : ℕ) {f : ℕ → ℝ} (h : ∀ i ≤ B, 0 ≤ f i)
    {k : ℕ} (hk : k ≤ B) : 0 ≤ s.load B f k :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr s.hq1.le) (h _ hk))
    (mul_nonneg s.hq.le (h _ (min_le_left _ _)))

def test (z : ℝ) (g : ℕ → ℝ) (k : ℕ) := g k / z^k

theorem clip {B k : ℕ} {f : ℕ → ℝ}
    (hk : k ≤ B) (ht : f (B+1) ≤ f B) :
    (1-s.q)*f k + s.q*f (k+1) ≤ s.load B f k := by
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ s.hq.le)
  rcases hk.eq_or_lt with rfl|h
  · simpa using ht
  rw [min_eq_right h]

/-- Every price supersolution holds both for bypass and for a powered
decision. The first inequality is needed even at positive stock. -/
theorem super (B : ℕ) {z : ℝ} (hz : z ∈ Ioc (0:ℝ) 1) {k : ℕ} (hk : k ≤ B) :
    let f := fun j : ℕ => 1/z^j
    s.b * s.load B f k ≤ s.price z * f k ∧ s.step B f k ≤ s.price z * f k := by
  let f := fun j : ℕ => 1/z^j
  have hp := hz.1
  have hl (j : ℕ) (hj : j ≤ B) :
      s.load B f j ≤ (1-s.q+s.q/z)*f j := by
    have hh : f (min B (j+1)) ≤ f (j+1) := by
      exact one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_of_le_one hp.le hz.2
        (min_le_right _ _))
    apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh s.hq.le))
    unfold f
    rw [pow_succ]
    exact le_of_eq (by field_simp)
  have he : s.b * s.load B f k ≤ s.price z * f k := by
    apply (mul_le_mul_of_nonneg_left (hl k hk) s.hb.le).trans
    rw [price,mul_left_comm s.b, mul_assoc]
    have hh : s.b ≤ s.a + s.u*max s.b (s.v*z) := by
      unfold a
      linarith [mul_le_mul_of_nonneg_left (le_max_left s.b (s.v*z)) s.hu.le]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (by unfold f; positivity))
      (add_pos (sub_pos.mpr s.hq1) (div_pos s.hq hp)).le
  refine ⟨he,?_⟩
  rw [step]
  split
  · exact he
  rename_i h
  have hh : f (k-1) = z * f k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    simp only [f,Nat.succ_sub_one,pow_succ]
    field_simp
  apply (add_le_add (mul_le_mul_of_nonneg_left (hl k hk) s.apos.le)
    (mul_le_mul_of_nonneg_left (hl (k-1) (by omega)) s.cpos.le)).trans
  rw [hh]
  have h1 := mul_le_mul_of_nonneg_left (le_max_right s.b (s.v*z)) s.hu.le
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (le_refl s.a) h1)
    (add_pos (sub_pos.mpr s.hq1) (div_pos s.hq hp)).le
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ f k by unfold f; positivity)
  unfold price c
  linarith

end RenewableSelfRevision.Formation.Supply

namespace RenewableSelfRevision.Formation.Supply
variable (s : Supply)

def correction (z : ℝ) (g : ℕ → ℝ) (k : ℕ) :=
  s.U/z * (g (k+1)-g k) + s.D*z*(g (k-1)-g k)

theorem sub_interior {z : ℝ} (hz : s.pivot ≤ z) (B : ℕ) {g : ℕ → ℝ}
    (ht : test z g (B+1) ≤ test z g B) (k : ℕ) (hk : k ≤ B) (h0 : 0 < k) :
    (s.price z * g k + s.correction z g k) / z^k ≤ s.step B (test z g) k := by
  have hp := s.pivot_range.1.trans_le hz
  have hs := s.clip hk ht
  rw [step, if_neg h0.ne']
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left hs s.apos.le) le_rfl)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  rw [load, Nat.succ_sub_one, min_eq_right hk]
  rw [s.price_form hz, correction, U, D]
  simp only [test, pow_succ, Nat.succ_sub_one]
  exact le_of_eq (by field_simp; ring)

structure Sub (B : ℕ) (r : ℝ) (f : ℕ → ℝ) : Prop where
  nn : ∀ k ≤ B, 0 ≤ f k
  pos : 0 < f 1
  step : ∀ k ≤ B, r * f k ≤ s.step B f k

theorem sub {z : ℝ} (hz : s.pivot ≤ z) (B : ℕ) {g : ℕ → ℝ} {e : ℝ}
    (hg : ∀ k ≤ B, 0 ≤ g k) (hg1 : 0 < g 1)
    (ht : test z g (B+1) ≤ test z g B)
    (h0 : (s.price z - e) * g 0 ≤ s.b*((1-s.q)*g 0+s.q*(g 1/z)))
    (h : ∀ k ≤ B, 0 < k → -e * g k ≤ s.correction z g k) :
    s.Sub B (s.price z - e) (test z g) := by
  have hp := s.pivot_range.1.trans_le hz
  refine ⟨fun k hk => div_nonneg (hg _ hk) (pow_pos hp _).le,
    div_pos hg1 (pow_pos hp _), ?_⟩
  intro k hk
  by_cases hk' : k = 0
  · subst k
    rw [step,if_pos rfl]
    apply le_trans _ (mul_le_mul_of_nonneg_left (s.clip hk ht) s.hb.le)
    simpa [test] using h0
  apply le_trans _ (s.sub_interior hz B ht k hk (Nat.pos_of_ne_zero hk'))
  rw [test,mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith [h k hk (Nat.pos_of_ne_zero hk')])
    (pow_pos hp k).le

end RenewableSelfRevision.Formation.Supply
