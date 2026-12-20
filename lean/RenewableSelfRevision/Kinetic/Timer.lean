import RenewableSelfRevision.Kinetic.Precision

/-! A finite timer for all rates in the box. The protocol reads only ticks
and completed signs. Centre times occur solely in the support proof. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic.Precision
open Set Real Filter Topology Finset
open scoped Classical

variable {l H ε δ L η J r p x y : ℝ} {m n : ℕ}

def stopTime (l : ℝ) := 1/l+2
def tick (m : ℕ) (x : ℝ) := ⌊m*x⌋₊
def early (m : ℕ) (r : ℝ) := Ioc (1/r-1/m) (1/r+1/m)

structure Timer (l H ε δ L η J : ℝ) extends Choice H ε δ L η J where
  low : 0 < l
  res : ℕ
  mesh : 1 < (res:ℝ)
  fast : H < res
  fine : 2 * count / slack s L H < res

theorem timer (C : Choice H ε δ L η J) (hl : 0 < l) : Nonempty (Timer l H ε δ L η J) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (max 1 H) (2*C.count / slack C.s L H))
  rw [max_lt_iff,max_lt_iff] at hm
  exact ⟨C,hl,m,hm.1.1,hm.1.2,hm.2⟩

theorem tick_bound (m : ℕ) (h : x ≤ y) : tick m x ≤ tick m y :=
  Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

theorem rounded (hm : 0 < (m:ℝ)) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : tick m x = tick m y) :
    |y-x| < 1/(m:ℝ) := by
  have ha := Nat.floor_le (mul_nonneg hm.le hx)
  have hb := Nat.lt_floor_add_one (m*x)
  have hc := Nat.floor_le (mul_nonneg hm.le hy)
  have hd := Nat.lt_floor_add_one (m*y)
  unfold tick at he
  rw [he] at ha hb
  rw [abs_lt,←neg_div,lt_div_iff₀ hm,div_lt_iff₀ hm]
  constructor <;> linarith

namespace Timer
variable (T : Timer l H ε δ L η J)

theorem res_pos : 0 < (T.res:ℝ) := zero_lt_one.trans T.mesh

theorem window (hr : r ∈ Icc l H) :
    0 < 1/r-1/T.res ∧ 1/r-1/T.res < 1/r+1/T.res ∧ 1/r+1/T.res < stopTime l := by
  have hp := T.low.trans_le hr.1
  have hu := one_div_lt_one_div_of_lt hp (hr.2.trans_lt T.fast)
  have he := one_div_le_one_div_of_le T.low hr.1
  have hm := T.res_pos
  have hn := one_div_lt_one_div_of_lt zero_lt_one T.mesh
  unfold stopTime
  exact ⟨sub_pos.mpr hu,by linarith [one_div_pos.mpr hm],by linarith⟩

def same (t : Fin T.count → ℝ) : Set ℝ :=
  {A | ∃ u : Fin T.count → ℝ,
    (∀ i, u i ∈ Icc 0 (stopTime l) ∧ tick T.res (t i) = tick T.res (u i)) ∧ A = ∑ i, u i}

theorem finite_timer {t : Fin T.count → ℝ} (ht : ∀ i, t i ∈ Icc 0 (stopTime l)) :
    ∃ code : Fin T.count → Fin (tick T.res (stopTime l)+1),
      ∀ i, (code i).val = tick T.res (t i) :=
  ⟨fun i => ⟨_,Nat.lt_succ.mpr (tick_bound _ (ht i).2)⟩,fun _ => rfl⟩

theorem exposure (hr : r ∈ Icc l H) {t : Fin T.count → ℝ}
    (ht : ∀ i, t i ∈ early T.res r) :
    (T.same t).Nonempty ∧ ∀ A ∈ T.same t, |A-T.count/r| < slack T.s L H := by
  obtain ⟨ha,_,hb⟩ := T.window hr
  have hu (i) : t i ∈ Icc 0 (stopTime l) :=
    ⟨ha.le.trans (ht i).1.le,(ht i).2.trans hb.le⟩
  refine ⟨⟨_,t,fun i => ⟨hu i,rfl⟩,rfl⟩,?_⟩
  rintro A ⟨u,h,rfl⟩
  have hv (i) : |u i-1/r| ≤ 2/(T.res:ℝ) := by
    have hh := rounded T.res_pos (hu i).1 (h i).1.1 (h i).2
    have hi : |t i-1/r| ≤ 1/(T.res:ℝ) := abs_le.mpr
      ⟨by linarith [(ht i).1],by linarith [(ht i).2]⟩
    exact (abs_sub_le _ (t i) _).trans (by rw [show 2/(T.res:ℝ)=1/T.res+1/T.res by ring]; exact add_le_add hh.le hi)
  have hi := (abs_sum_le_sum_abs (fun i => u i-1/r) univ).trans
    (sum_le_sum (fun i _ => hv i))
  rw [sum_sub_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul,
    ←mul_div_assoc,mul_one] at hi
  refine hi.trans_lt ?_
  rw [←mul_div_assoc,div_lt_iff₀ T.res_pos]
  linarith [(div_lt_iff₀ (slack_pos T.tilt T.alpha T.high)).mp T.fine]

theorem report (hr : r ∈ Icc l H) {t : Fin T.count → ℝ} (ht : ∀ i, t i ∈ early T.res r) :
    let D := T.spreadSet l (T.same t)
    r ∈ D ∧ sSup D - sInf D < ε :=
  T.width T.low hr (T.exposure hr ht).1 (T.exposure hr ht).2

end Timer
end RenewableSelfRevision.Kinetic.Precision
