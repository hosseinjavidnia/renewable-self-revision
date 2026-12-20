import RenewableSelfRevision.ReturnTime.Barrier
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open MeasureTheory Set Filter
open scoped ENNReal Classical
variable {S : Type*}

theorem order_sum [Countable S] {f : ℕ → Mass S} (hf : Monotone f) :
    (∑' i, ⨆ n, f n i) = ⨆ n, ∑' i, f n i := by
  letI : MeasurableSpace S := ⊤
  letI : MeasurableSingletonClass S := ⟨fun _ => trivial⟩
  simp only [←lintegral_count]
  exact lintegral_iSup (fun _ => measurable_of_countable _) hf

def point (o : S) : Mass S := fun i => if i=o then 1 else 0
def skip (o : S) (p : Mass S) : Mass S := fun i => if i=o then 0 else p i

theorem point_dot (o : S) (v : Mass S) : dot (point o) v = v o := by
  rw [dot,tsum_eq_single o (fun j hj => by simp [point,hj])]
  simp [point]

theorem skip_dot (o : S) (p v : Mass S) : dot (skip o p) v = dot p (skip o v) := by
  apply tsum_congr
  intro i
  by_cases h : i=o <;>simp [skip,h]

theorem total (p : Mass S) (o : S) : ∑' i, p i = p o + ∑' i, skip o p i :=
  ENNReal.tsum_eq_add_tsum_ite o

theorem point_mass (o : S) : ∑' i, point o i = 1 := tsum_ite_eq o 1

theorem split_left (p q v : Mass S) :
    dot (p+q) v = dot p v + dot q v := by
  simp [dot,add_mul,ENNReal.tsum_add]

theorem split_right (p u v : Mass S) :
    dot p (u+v) = dot p u + dot p v := by
  simp [dot,mul_add,ENNReal.tsum_add]

theorem skip_le (p : Mass S) (o : S) : skip o p ≤ p := by
  intro i
  unfold skip
  split_ifs
  · exact zero_le _
  exact le_rfl

theorem skip_mono {p q : Mass S} (o : S) (h : p ≤ q) :
    skip o p ≤ skip o q := by
  intro i
  unfold skip
  split_ifs
  · exact le_rfl
  exact h _

theorem push_total (p : Mass S) (P : Chain S) :
    ∑' i, send p P.K i = ∑' i, p i := by
  simp only [send]
  rw [ENNReal.tsum_comm]
  simp [ENNReal.tsum_mul_left,P.rows]

theorem through [Countable S] {p : ℕ → Mass S} (K : Rows S) (hp : Monotone p) (j : S) :
    send (fun i => ⨆ n, p n i) K j = ⨆ n, send (p n) K j := by
  simp only [send,ENNReal.iSup_mul]
  exact order_sum (f:=fun n i => p n i*K i j)
    (fun _ _ h i => mul_le_mul' (hp h i) le_rfl)

theorem time_total [Countable S] {p : ℕ → Mass S} (h : Mass S) (hp : Monotone p) :
    dot (fun i => ⨆ n, p n i) h = ⨆ n, dot (p n) h := by
  simp only [dot,ENNReal.iSup_mul]
  exact order_sum (f:=fun n i => p n i*h i) (fun _ _ e i => mul_le_mul' (hp e i) le_rfl)

end RenewableSelfRevision.ReturnTime
