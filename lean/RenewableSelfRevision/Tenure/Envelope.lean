import RenewableSelfRevision.Formation.History

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Topology
open scoped Classical

structure Case where
  ξ : ℝ
  H : ℝ
  J : ℝ
  b : ℝ
  δ : ℝ
  σ : ℝ
  eroded : ξ ∈ Set.Ioo (0:ℝ) 1
  aligned : H ∈ Set.Icc (0:ℝ) 1
  wrong : J ∈ Set.Icc (0:ℝ) H
  passive : b ∈ Set.Icc (0:ℝ) 1
  exception : δ ∈ Set.Icc (0:ℝ) (1-H)
  grip : σ ∈ Set.Icc (0:ℝ) 1

namespace Case
variable (C : Case) {T z : ℝ}

def B := (C.H+C.J)/2+C.δ
def a := C.δ+C.H*(1+C.σ)/2
def wait := 1/(1-C.ξ*C.b)
def h := C.H*(1-C.σ)*C.wait/2
def stay := 1/(1-C.ξ*C.B)
def change := (1+C.ξ*C.h)/(1-C.ξ*C.a)
def bound := max C.wait (max C.stay C.change)
def cutoff := max C.b (max C.B ((C.a+C.h)/(1+C.ξ*C.h)))
def credit (T : ℝ) := C.σ*T+(1-C.σ)*C.wait
def rival (T : ℝ) := C.δ*T+C.H*T/2 + max (C.J*T) (C.H*C.credit T)/2
def response (T : ℝ) := 1+C.ξ*C.rival T

theorem denom {x : ℝ} (hx : x ≤ 1) : 0 < 1-C.ξ*x :=
  sub_pos.mpr ((mul_le_of_le_one_right C.eroded.1.le hx).trans_lt C.eroded.2)

theorem wait_pos : 0 < C.wait := one_div_pos.mpr (C.denom C.passive.2)
theorem h_nn : 0 ≤ C.h :=
  div_nonneg (mul_nonneg (mul_nonneg C.aligned.1 (sub_nonneg.mpr C.grip.2))
    C.wait_pos.le) (by norm_num)

theorem B_le : C.B ≤ 1 := by unfold B; linarith [C.exception.2,C.wrong.2]
theorem a_le : C.a ≤ 1 := by
  unfold a
  linarith [C.exception.2,mul_le_of_le_one_right C.aligned.1 C.grip.2]

theorem bound_pos : 0 < C.bound :=
  C.wait_pos.trans_le (le_max_left _ _)

theorem rule (T : ℝ) :
    C.response T = max (1+C.ξ*C.B*T) (1+C.ξ*(C.a*T+C.h)) := by
  have he := C.eroded.1
  unfold response rival B a h credit
  rcases le_total (C.J*T) (C.H*(C.σ*T+(1-C.σ)*C.wait)) with hh|hh
  · rw [max_eq_right hh,max_eq_right]
    · ring
    linarith [mul_le_mul_of_nonneg_left hh he.le]
  rw [max_eq_left hh,max_eq_left]
  · ring
  linarith [mul_le_mul_of_nonneg_left hh he.le]

theorem least : C.bound ≤ T ↔ C.wait ≤ T ∧ C.response T ≤ T := by
  rw [bound,C.rule,max_le_iff,max_le_iff,max_le_iff,stay,change,
    div_le_iff₀ (C.denom C.B_le),div_le_iff₀ (C.denom C.a_le)]
  exact and_congr_right fun _ => and_congr (by constructor <;> intro hh <;> linarith)
    (by constructor <;> intro hh <;> linarith)

theorem inverse : C.cutoff = (1-1/C.bound)/C.ξ := by
  have he := C.eroded.1
  have hh : 0 < 1+C.ξ*C.h := add_pos_of_pos_of_nonneg one_pos (mul_nonneg he.le C.h_nn)
  let f (x : ℝ) := (1-1/x)/C.ξ
  have hm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f (max x y) = max (f x) (f y) := by
    have hu (v w : ℝ) (h : 0 < v) (hle : v ≤ w) : f v ≤ f w :=
      div_le_div_of_nonneg_right (sub_le_sub_left (one_div_le_one_div_of_le h hle) _) he.le
    rcases le_total x y with h|h
    · rw [max_eq_right h,max_eq_right (hu _ _ hx h)]
    rw [max_eq_left h,max_eq_left (hu _ _ hy h)]
  have hs : 0 < C.stay := one_div_pos.mpr (C.denom C.B_le)
  have hc : 0 < C.change := div_pos hh (C.denom C.a_le)
  change C.cutoff = f C.bound
  rw [bound,hm C.wait_pos (hs.trans_le (le_max_left _ _)),hm hs hc,cutoff]
  have hw : f C.wait = C.b := by unfold f wait; rw [one_div_one_div]; field_simp; ring
  have hB : f C.stay = C.B := by unfold f stay; rw [one_div_one_div]; field_simp; ring
  rw [hw,hB]
  congr 2
  unfold f change
  rw [one_div_div,eq_div_iff he.ne',mul_comm _ C.ξ,←mul_div_assoc,eq_sub_iff_add_eq,←add_div,div_eq_iff hh.ne']
  ring

theorem enough (hz : 1-C.ξ*z > 0) :
    C.bound < 1/(1-C.ξ*z) ↔ C.cutoff < z := by
  rw [C.inverse,div_lt_iff₀ C.eroded.1,lt_div_iff₀ hz,
    sub_lt_comm,lt_div_iff₀ C.bound_pos]
  constructor <;> intro h <;> linarith

end Case
end RenewableSelfRevision.Tenure
