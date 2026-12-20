import RenewableSelfRevision.ReturnTime.Duration
noncomputable section
namespace RenewableSelfRevision.ReturnTime
open Filter Set
open scoped ENNReal Classical
variable {S : Type*} (P : Chain S) (h : Mass S)

/-- Probability the next event is observation at unit rate before
the holding time with mean h expires. -/
def take (h : Mass S) (i : S) := h i / (1+h i)
def go (P : Chain S) (h : Mass S) (i j : S) := P.K i j / (1+h i)

def arrivals (i : S) : ℕ → Mass S
  | 0 => 0
  | n+1 => point i + send (arrivals i n) (go P h)

def sample (i j : S) := (⨆ n, arrivals P h i n j) * take h j

theorem inc (i : S) : Monotone (arrivals P h i) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun _ => zero_le _
  | succ n ih =>
    rw [arrivals]
    conv_rhs => rw [arrivals]
    exact fun j => add_le_add_left (send_mono _ ih j) _

theorem enter (p : Mass S) (j : S) (n : ℕ) :
    send p (fun i => arrivals P h i (n+1)) j =
    p j + send (send p (fun i => arrivals P h i n)) (go P h) j := by
  unfold send
  simp only [arrivals,send,Pi.add_apply, mul_add,ENNReal.tsum_add,
    ←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_right,mul_assoc]
  have he : ∑' i, p i * point i j = p j := by
    rw [tsum_eq_single j (fun i hi => by simp [point,Ne.symm hi])]
    simp [point]
  rw [he,ENNReal.tsum_comm]

theorem observe [Countable S] (p : Mass S) (j : S) :
    send p (sample P h) j =
    (⨆ n, send p (fun i => arrivals P h i n) j) * take h j := by
  simp only [send,sample,←mul_assoc,ENNReal.mul_iSup,ENNReal.tsum_mul_right]
  rw [order_sum (f:=fun n i => p i*arrivals P h i n j)
    (fun _ _ hle i => mul_le_mul' le_rfl (inc P h i hle j))]

variable {P h}
theorem advance (D : Drift P h) {i j : S} (e : 0 < P.K i j) :
    0 < go P h i j :=
  ENNReal.div_pos e.ne' (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,D.holding _⟩).ne

theorem full (D : Drift P h) (i j : S) : 0 < sample P h i j := by
  have hh : ∃ n, 0 < arrivals P h i n j := by
    induction P.links i j with
    | refl => exact ⟨1,by simp [arrivals,point,send]⟩
    | @tail x y _ hh ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+1,?_⟩
      rw [arrivals,Pi.add_apply]
      apply lt_of_lt_of_le _ le_add_self
      exact lt_of_lt_of_le (ENNReal.mul_pos hn.ne' (advance D hh).ne')
        (ENNReal.le_tsum (f:=fun k => arrivals P h i n k * go P h k y) x)
  obtain ⟨n,hn⟩ := hh
  exact ENNReal.mul_pos (lt_of_lt_of_le hn (le_iSup (fun k => arrivals P h i k j) n)).ne'
    (ENNReal.div_pos (D.positive j).ne'
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top,D.holding _⟩).ne).ne'
end RenewableSelfRevision.ReturnTime
