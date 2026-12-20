import RenewableSelfRevision.Ensemble.Balanced

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble.Profiles

variable {b u q v t a : ℝ} {M i n : ℕ}

def ratio (b u q v : ℝ) := debit u q v / birth b u q
def profile (a t : ℝ) (M i : ℕ) := 1-a*t^i-a*(1-t)*i*t^M

theorem ratio_ok (L : Law b u q v) (hd : demand b u v < q) :
    ratio b u q v ∈ Set.Ioo (0:ℝ) 1 ∧ debit u q v = birth b u q * ratio b u q v := by
  refine ⟨⟨div_pos L.down L.up,(div_lt_one L.up).mpr ?_⟩,
    (mul_div_cancel₀ _ L.up.ne').symm⟩
  apply sub_pos.mp
  rw [compare L]
  exact mul_pos L.pos (sub_pos.mpr hd)

theorem identity (hr : debit u q v = birth b u q*t)
    (hi : 0 < i) (hm : i ≤ M) :
    action b u q v M i (profile a t M) =
      ideal b u v * profile a t M i - a*birth b u q*(1-t)^2*t^M := by
  have he : profile a t M (min M (i+1)) = profile a t M (i+1) := by
    rcases hm.eq_or_lt with h|h
    · subst i; rw [min_eq_left (by omega),profile,profile,pow_succ];push_cast;ring
    rw [min_eq_right h]
  rw [expansion hi hm,hr,he]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  unfold profile
  rw [Nat.succ_sub_one,pow_succ t (i+1),pow_succ t i]
  push_cast
  ring

theorem hard_bound (ht : t ∈ Set.Ioo (0:ℝ) 1) (ha : 0 < birth b u q)
    (hr : debit u q v = birth b u q*t)
    (hi : 0 < i) (hm : i ≤ M) :
    (ideal b u v-birth b u q*t^M)*(1-t^i) ≤
      action b u q v M i (fun j => 1-t^j) := by
  have hh : (1-t^(i+1))-(1-t^i) = (1-t)*t^i := by rw [pow_succ];ring
  have he : t*((1-t^i)-(1-t^(i-1))) = (1-t)*t^i := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [Nat.succ_sub_one,pow_succ];ring
  have hw : t^i ≤ t := (pow_le_pow_of_le_one ht.1.le ht.2.le
    (show 1 ≤ i from hi)).trans_eq (pow_one _)
  rw [expansion hi hm,hr,mul_assoc (birth b u q) t,he]
  rcases hm.eq_or_lt with h|h
  · subst i
    rw [min_eq_left (by omega)]
    linarith [mul_le_mul_of_nonneg_left hw (mul_pos ha (pow_pos ht.1 M)).le]
  rw [min_eq_right h,hh]
  linarith [mul_nonneg (mul_pos ha (pow_pos ht.1 M)).le
    (sub_nonneg.mpr (hw.trans ht.2.le))]

theorem drift_lower (L : Law b u q v) (hd : demand b u v < q) :
    let t := ratio b u q v
    ∀ᶠ M : ℕ in atTop, let r := ideal b u v-birth b u q*t^M
    0 < r ∧ r ≤ rho (stock b u q v M) ∧
    ∀ i, 0 < i → i ≤ M → ∀ n : ℕ, (1-t)*r^n ≤ safe b u q v M i n := by
  intro t
  obtain ⟨ht,he⟩ := ratio_ok L hd
  have hg := (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).const_mul (birth b u q)
  rw [mul_zero] at hg
  filter_upwards [hg.eventually_lt_const L.pos,eventually_gt_atTop (0:ℕ)] with M h hM
  have hr := sub_pos.mpr h
  obtain ⟨hh,h'⟩ := subtest L hM hr.le (fun i => 1-t^i) (by simp)
    (by simpa using sub_pos.mpr ht.2)
    (fun i _ => sub_le_self _ (pow_pos ht.1 _).le) (fun _ hi hm => hard_bound ht L.up he hi hm)
  refine ⟨hr,hh,fun i hi hm n => le_trans ?_ (h' _ hm n)⟩
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    ((pow_le_pow_of_le_one ht.1.le ht.2.le (show 1 ≤ i from hi)).trans_eq (pow_one _)) _)
      (pow_pos hr n).le

theorem drift_upper (L : Law b u q v) (hd : demand b u v < q) :
    let t := ratio b u q v
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ᶠ M : ℕ in atTop, let r := ideal b u v-c*t^M
      0 < r ∧ rho (stock b u q v M) ≤ r ∧
      ∀ i ≤ M, ∀ n : ℕ, Supply.scalar b u q v M i n ≤ A*r^n := by
  intro t
  obtain ⟨ht,he⟩ := ratio_ok L hd
  obtain ⟨p,hp,hp'⟩ := exists_between ((div_lt_one L.pos).mpr L.hi)
  let a := 1-p
  have hp0 := (div_pos L.hb L.pos).trans hp
  have ha : 0 < a := sub_pos.mpr hp'
  have hu : 0 < 1-t := sub_pos.mpr ht.2
  have hb := L.up
  let c := a*birth b u q*(1-t)^2
  have hc : 0 < c := by unfold c;positivity
  have hi := (tendsto_pow_atTop_nhds_zero_of_lt_one ht.1.le ht.2).const_mul c
  rw [mul_zero] at hi
  have h₀ := (hi.const_sub (ideal b u v)).mul_const p
  rw [sub_zero] at h₀
  have h₁ := (tendsto_pow_const_mul_const_pow_of_lt_one 1 ht.1.le ht.2).const_mul (a*(1-t))
  simp only [pow_one,mul_zero] at h₁
  refine ⟨c,(p/2)⁻¹,hc,by positivity,?_⟩
  filter_upwards [hi.eventually_lt_const L.pos,
    h₀.eventually_const_lt ((div_lt_iff₀' L.pos).mp hp),
    h₁.eventually_lt_const (half_pos hp0),eventually_gt_atTop (0:ℕ)] with M h h' hg hM
  have hr := sub_pos.mpr h
  have hf (i : ℕ) (hm : i ≤ M) : p/2 ≤ profile a t M i ∧ profile a t M i ≤ 1 := by
    have hh := pow_pos ht.1 M
    have hw := pow_pos ht.1 i
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_one₀ ht.1.le ht.2.le (n:=i)) ha.le
    have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (show (i:ℝ) ≤ M by exact_mod_cast hm) hh.le) (mul_pos ha hu).le
    unfold profile
    have h₃ : a = 1-p := rfl
    constructor <;> linarith [mul_pos ha hw,mul_nonneg (mul_pos ha hu).le
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) hh.le)]
  refine ⟨hr,supertest L (half_pos hp0) hr.le (profile a t M) hf ?_⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl|hpos
  · have hzero : profile a t M 0 = p := by simp [profile,a]
    rw [action,if_pos rfl,receipt,hzero]
    apply le_trans _ h'.le
    apply mul_le_of_le_one_right L.hb.le
    have ht₀ := mul_le_mul_of_nonneg_left hp'.le (sub_pos.mpr L.hq.2).le
    linarith [mul_le_mul_of_nonneg_left (hf (min M (0+1)) (min_le_left ..)).2 L.hq.1.le]
  rw [identity he hpos hi,sub_mul (ideal b u v),sub_le_sub_iff_left]
  exact mul_le_of_le_one_right (mul_pos hc (pow_pos ht.1 _)).le (hf i hi).2
end RenewableSelfRevision.Ensemble.Profiles
