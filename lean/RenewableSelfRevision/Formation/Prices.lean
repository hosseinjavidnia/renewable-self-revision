import RenewableSelfRevision.Perron.Loss
import RenewableSelfRevision.Formation.Transfer

open Real Set
noncomputable section
namespace RenewableSelfRevision.Formation

/-- Positive passive and powered service, independent binary flags. -/
structure Supply where
  b : ℝ
  v : ℝ
  u : ℝ
  q : ℝ
  hb : 0 < b
  hv : b < v
  hu : 0 < u
  hu1 : u < 1
  hq : 0 < q
  hq1 : q < 1

namespace Supply

variable (s : Supply)

def a := (1-s.u)*s.b
def c := s.u*s.v
def R := s.a+s.c
def d := s.c/s.R
def pivot := s.b/s.v
def price (z : ℝ) := (1-s.q+s.q/z)*(s.a+s.u*max s.b (s.v*z))
def U := s.a*s.q
def D := s.c*(1-s.q)

theorem vpos : 0 < s.v := s.hb.trans s.hv
theorem apos : 0 < s.a := mul_pos (sub_pos.mpr s.hu1) s.hb
theorem cpos : 0 < s.c := mul_pos s.hu s.vpos
theorem Rpos : 0 < s.R := add_pos s.apos s.cpos
theorem Upos : 0 < s.U := mul_pos s.apos s.hq
theorem Dpos : 0 < s.D := mul_pos s.cpos (sub_pos.mpr s.hq1)
theorem pivot_range : s.pivot ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos s.hb s.vpos, (div_lt_one s.vpos).mpr s.hv⟩

theorem d_range : s.u < s.d ∧ s.d < 1 := by
  rw [d,lt_div_iff₀ s.Rpos,div_lt_one s.Rpos,R]
  refine ⟨?_,lt_add_of_pos_left _ s.apos⟩
  have hh := mul_pos (mul_pos s.hu (sub_pos.mpr s.hu1)) (sub_pos.mpr s.hv)
  unfold a c
  linarith

theorem price_pos {z : ℝ} (hz : 0 < z) : 0 < s.price z :=
  mul_pos (add_pos (sub_pos.mpr s.hq1) (div_pos s.hq hz))
    (add_pos s.apos (mul_pos s.hu (s.hb.trans_le (le_max_left _ _))))

theorem price_high {z : ℝ} (hz : s.pivot ≤ z) :
    s.price z = (1-s.q+s.q/z) * (s.a+s.c*z) := by
  rw [price, max_eq_right ((div_le_iff₀' s.vpos).mp hz), c, mul_assoc]

theorem price_low {z : ℝ} (hz : z ≤ s.pivot) :
    s.price z = (1-s.q+s.q/z) * s.b := by
  rw [price, max_eq_left ((le_div_iff₀' s.vpos).mp hz), a]
  ring

theorem price_one : s.price 1 = s.R := by
  rw [s.price_high s.pivot_range.2.le, R]
  ring

theorem price_form {z : ℝ} (hz : s.pivot ≤ z) :
    s.price z = s.a*(1-s.q) + s.c*s.q + s.D*z + s.U/z := by
  have h := (s.pivot_range.1.trans_le hz).ne'
  rw [s.price_high hz,D,U]
  field_simp
  ring

theorem pivot_min {z : ℝ} (hz : z ≤ s.pivot) (hp : 0 < z) :
    s.price s.pivot ≤ s.price z := by
  rw [s.price_low hz,s.price_low le_rfl]
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_left s.hq.le hp hz)) s.hb.le

theorem price_diff {z y : ℝ} (hz : s.pivot ≤ z) (hy : s.pivot ≤ y) :
    (s.price y - s.price z)*(z*y) = (y-z)*(s.D*z*y - s.U) := by
  have h := (s.pivot_range.1.trans_le hz).ne'
  have k := (s.pivot_range.1.trans_le hy).ne'
  rw [s.price_form hz,s.price_form hy]
  field_simp
  ring

/-- First-order conditions with both endpoints. -/
structure Optimal (z : ℝ) : Prop where
  range : z ∈ Icc s.pivot 1
  lower : s.U < s.D*z^2 → z = s.pivot
  upper : s.D*z^2 < s.U → z = 1

def choice := max s.pivot (min 1 (sqrt (s.U / s.D)))

theorem chosen : s.Optimal s.choice := by
  have hd := s.Dpos
  have hu := s.Upos
  have h := sq_sqrt (div_pos hu hd).le
  have hs := sqrt_pos_of_pos (div_pos hu hd)
  have hl := s.pivot_range
  constructor
  · exact ⟨le_max_left _ _,max_le hl.2.le (min_le_left _ _)⟩
  · intro hm
    by_contra hn
    have hc : s.choice ≤ sqrt (s.U/s.D) := by
      unfold choice at *
      exact le_trans (le_of_eq (max_eq_right (lt_of_not_ge
        (fun hh => hn (max_eq_left hh))).le)) (min_le_right _ _)
    have hc0 : 0 < s.choice := hl.1.trans_le (le_max_left _ _)
    have hsq : s.choice^2 ≤ s.U/s.D := by nlinarith
    rw [le_div_iff₀ hd] at hsq
    linarith
  · intro hm
    by_contra hn
    have hc : sqrt (s.U/s.D) ≤ s.choice := by
      unfold choice at *
      exact le_trans (le_of_eq (min_eq_right (lt_of_not_ge
        (fun hh => hn (by rw [min_eq_left hh, max_eq_right hl.2.le]))).le).symm)
        (le_max_right _ _)
    have hsq : s.U/s.D ≤ s.choice^2 := by nlinarith
    rw [div_le_iff₀ hd] at hsq
    linarith

end Supply
end RenewableSelfRevision.Formation

namespace RenewableSelfRevision.Formation.Supply
variable (s : Supply)

theorem minimum {z : ℝ} (hz : s.Optimal z) :
    IsLeast (s.price '' Ioc (0:ℝ) 1) (s.price z) := by
  have hp := s.pivot_range.1.trans_le hz.range.1
  have aux : ∀ y, s.pivot ≤ y → y ≤ 1 → s.price z ≤ s.price y := by
    intro y hy hy1
    have hy' := s.pivot_range.1.trans_le hy
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ (mul_pos hp hy')
    rw [s.price_diff hz.range.1 hy]
    rcases lt_trichotomy y z with h|rfl|h
    · have h1 : s.D*z^2 ≤ s.U := le_of_not_gt fun hh =>
        h.not_ge ((hz.lower hh).le.trans hy)
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le)
        (sub_nonpos.mpr (by linarith [mul_le_mul_of_nonneg_left h.le (mul_pos s.Dpos hp).le]))
    · simp
    · have h1 : s.U ≤ s.D*z^2 := le_of_not_gt fun hh =>
        h.not_ge (hy1.trans (hz.upper hh).symm.le)
      exact mul_nonneg (sub_nonneg.mpr h.le)
        (sub_nonneg.mpr (by linarith [mul_le_mul_of_nonneg_left h.le (mul_pos s.Dpos hp).le]))
  refine ⟨⟨z,⟨hp,hz.range.2⟩,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  rcases le_total s.pivot y with h|h
  · exact aux y h hy.2
  exact (aux _ le_rfl s.pivot_range.2.le).trans (s.pivot_min h hy.1)

theorem threshold : s.price s.choice = s.R ↔ s.d ≤ s.q := by
  have hh : s.d ≤ s.q ↔ s.D ≤ s.U := by
    rw [d,div_le_iff₀ s.Rpos,R,D,U]
    constructor <;> intro he <;> linarith
  rw [hh]
  constructor
  · intro he
    have hc := s.chosen
    by_contra! h
    have hm : s.choice < 1 := lt_of_le_of_ne hc.range.2 fun e =>
      s.pivot_range.2.ne ((hc.lower (by rw [e]; simpa using h)).symm.trans e)
    have h1 : s.U ≤ s.D*s.choice^2 := le_of_not_gt fun hx => hm.ne (hc.upper hx)
    have h0 : 0 < s.choice := s.pivot_range.1.trans_le hc.range.1
    have h2 := mul_pos (mul_pos s.Dpos h0) (sub_pos.mpr hm)
    have h3 := mul_pos (sub_pos.mpr hm)
      (show 0 < s.D*s.choice*1 - s.U by linarith)
    rw [← s.price_diff hc.range.1 s.pivot_range.2.le, he, s.price_one] at h3
    linarith
  intro h
  have ho : s.Optimal 1 := ⟨⟨s.pivot_range.2.le,le_rfl⟩,
    fun he => False.elim (by linarith), fun _ => rfl⟩
  exact ((s.minimum s.chosen).unique (s.minimum ho)).trans s.price_one

theorem sixty (i : Plant) (hb : s.b < 0.51) (hv : i.lower ≤ s.v)
    (hu : s.u = 0.5) (hq : s.q = 0.60) : s.price s.choice < s.R := by
  have hv' : 0.79 ≤ s.v := by
    cases i <;> norm_num [Plant.lower] at hv <;> linarith
  have ht : s.q < s.d := by
    rw [d,lt_div_iff₀ s.Rpos,R,a,c,hq,hu]
    linarith
  have hu' := (s.minimum s.chosen).2 (show s.price 1 ∈ s.price '' Ioc (0:ℝ) 1 from
    ⟨1,by simp,rfl⟩)
  rw [s.price_one] at hu'
  exact lt_of_le_of_ne hu' fun e => ht.not_ge (s.threshold.mp e)

end RenewableSelfRevision.Formation.Supply
