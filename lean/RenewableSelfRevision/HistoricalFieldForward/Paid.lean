import RenewableSelfRevision.HistoricalFieldForward.Between
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure

namespace Pay
def seen (j : Fin 6) (n : ℝ) : ℝ := ↑⌊(n + 5 - (j.val:ℝ)) / 6⌋
def labels (j k : Fin 6) (n : ℝ) := seen j n + seen k n

theorem fiber (j : Fin 6) (n : ℕ) :
    seen j n = ((n / 6 : ℕ):ℝ) + if j.val < n % 6 then 1 else 0 := by
  have hn : (n:ℝ) = 6 * ((n / 6 : ℕ):ℝ) + ((n % 6 : ℕ):ℝ) := by
    exact_mod_cast (Nat.div_add_mod n 6).symm
  have hj : (j.val:ℝ) < 6 := by exact_mod_cast j.isLt
  have hk : ((n % 6 : ℕ):ℝ) < 6 := by exact_mod_cast Nat.mod_lt n (by decide : 0 < 6)
  have he : (0:ℝ) ≤ ((n % 6 : ℕ):ℝ) := Nat.cast_nonneg _
  have hx : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
  unfold seen
  split_ifs with h
  · have hh : (j.val:ℝ) + 1 ≤ ((n % 6 : ℕ):ℝ) := by exact_mod_cast h
    have e : ⌊((n:ℝ)+5-j.val)/6⌋ = ((n/6:ℕ):ℤ)+1 := by
      rw [Int.floor_eq_iff]
      simp only [Int.cast_natCast,Int.cast_add,Int.cast_one]
      constructor <;> linarith
    rw [e]
    simp only [Int.cast_add,Int.cast_natCast,Int.cast_one]
  have hh : ((n % 6 : ℕ):ℝ) ≤ j.val := by exact_mod_cast not_lt.mp h
  have he' : (j.val:ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
  have e : ⌊((n:ℝ)+5-j.val)/6⌋ = ((n/6:ℕ):ℤ) := by
    rw [Int.floor_eq_iff]
    simp only [Int.cast_natCast]
    constructor <;> linarith
  simp only [e,Int.cast_natCast,add_zero]

theorem share (j k : Fin 6) (n : ℝ) : |labels j k n - n/3| ≤ 2 := by
  have he (u : Fin 6) : |seen u n - n/6| ≤ 1 := by
    have hp : (u.val:ℝ) < 6 := by exact_mod_cast u.isLt
    have hq : (u.val:ℝ) ≤ 5 := by exact_mod_cast (show u.val ≤ 5 by omega)
    have hx : (0:ℝ) ≤ u.val := Nat.cast_nonneg _
    rw [seen,abs_le]
    constructor <;> linarith [Int.floor_le ((n+5-u.val)/6),Int.lt_floor_add_one ((n+5-u.val)/6)]
  rw [labels,abs_le]
  constructor <;> linarith [abs_le.mp (he j),abs_le.mp (he k)]

theorem limit {N : ℝ → ℝ} {a : ℝ} (h : Tendsto (fun t => N t / t) atTop (𝓝 a))
    (j k : Fin 6) : Tendsto (fun t => labels j k (N t) / t) atTop (𝓝 (a/3)) := by
  have hh : Tendsto (fun t => (labels j k (N t) - N t/3)/t) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds (x:=(2:ℝ)) |>.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hx]
    exact div_le_div_of_nonneg_right (share _ _ _) hx.le
  have hl := hh.add (h.div_const 3)
  rw [zero_add] at hl
  exact hl.congr fun t => by ring

end Pay

end RenewableSelfRevision.HistoricalFieldForward
