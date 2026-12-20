import RenewableSelfRevision.HistoricalDynamics.Kernel

noncomputable section
namespace RenewableSelfRevision.HistoricalDynamics.Network
open Filter Topology Finset
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (N : Network S A)
abbrev Policy (S A : Type*) := List S → S → A

/-- History is stored in reverse temporal order. -/
def life (π : Policy S A) : ℕ → List S → S → ℝ
  | 0, _, _ => 1
  | n+1, h, x => N.row x (π h x) (life π n (x::h))

def hit (π : Policy S A) : ℕ → List S → S → ℝ
  | 0, _, x => if N.v x = 1 then 1 else 0
  | n+1, h, x => if N.v x = 1 then 1 else N.row x (π h x) (hit π n (x::h))

def greedy : Policy S A := fun _ => N.best N.v

def finiteBest (t : ℕ) : Policy S A := fun h => N.best (N.V (t-h.length-1))

variable (π : Policy S A)

theorem lifeUpper (n : ℕ) (h : List S) (x : S) : N.life π n h x ≤ N.V n x := by
  induction n generalizing h x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [life,V]
    exact (N.rowMono _ _ (ih _)).trans (N.rowBest _ _ _)

theorem finiteExact (t n : ℕ) (h : List S) (x : S) (ht : h.length + n = t) :
    N.life (N.finiteBest t) n h x = N.V n x := by
  induction n generalizing h x with
  | zero => rfl
  | succ n ih =>
    have hh : N.life (N.finiteBest t) n (x::h) = N.V n :=
      funext (fun y => ih _ y (by simp; omega))
    rw [life,hh,V,finiteBest,show t - h.length - 1 = n by omega]
    rfl

theorem lifeGreedy (n : ℕ) (h : List S) (x : S) : N.v x ≤ N.life N.greedy n h x := by
  induction n generalizing h x with
  | zero => exact (N.bounded x).2
  | succ n ih =>
    rw [N.fixed x,life]
    exact N.rowMono _ _ (ih _)

theorem survivalLimit (h : List S) (x : S) :
    Tendsto (fun n => N.life N.greedy n h x) atTop (𝓝 (N.v x)) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (N.limit x)
    (fun n => N.lifeGreedy n h x) (fun n => N.lifeUpper _ n h x)

theorem hitBounds (n : ℕ) (h : List S) (x : S) :
    0 ≤ N.hit π n h x ∧ N.hit π n h x ≤ N.v x := by
  induction n generalizing h x with
  | zero =>
    rw [hit]
    split <;> simp_all [N.bounded]
  | succ n ih =>
    rw [hit]
    split
    · simp_all
    refine ⟨sum_nonneg (fun y _ => mul_nonneg (N.pos _ _ y) (ih _ y).1),?_⟩
    exact (N.rowMono x _ (fun y => (ih _ y).2)).trans
      ((N.rowBest _ _ _).trans (N.fixed x).ge)

theorem compareAdd {m : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (bound : ∀ h x, N.life π m h x ≤ N.hit π m h x + a) (n : ℕ) (h : List S) (x : S) :
    N.life π (m+n) h x ≤ N.hit π (m+n) h x + a * N.V n x := by
  induction n generalizing h x with
  | zero => simpa [V] using bound h x
  | succ n ih =>
    rw [← Nat.add_assoc,hit]
    split
    · exact ((N.lifeUpper _ _ _ _).trans (N.Vle _ _)).trans
        (le_add_of_nonneg_right (mul_nonneg ha (N.Vpos _ _)))
    rw [life]
    refine (N.rowMono x _ (ih (x::h))).trans ?_
    have he := mul_le_mul_of_nonneg_left (N.rowBest (N.V n) x (π h x)) ha
    rw [V]
    refine le_trans ?_ (add_le_add_left he _)
    simp only [row,mul_add,Finset.sum_add_distrib,Finset.mul_sum,mul_left_comm]
    exact le_rfl

theorem blocks {H : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (gap : ∀ x, N.v x ≠ 1 → N.V H x ≤ r) (k : ℕ) (h : List S) (x : S) :
    N.life π (k*H) h x ≤ N.hit π (k*H) h x + r^k := by
  induction k generalizing h x with
  | zero =>
    rw [zero_mul,pow_zero,life]
    exact le_add_of_nonneg_left (N.hitBounds _ _ _ _).1
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ]
    by_cases hx : N.v x = 1
    · have he : N.hit π (k*H+H) h x = 1 := by cases k*H+H <;> simp [hit,hx]
      rw [he]
      exact ((N.lifeUpper _ _ _ _).trans (N.Vle _ _)).trans (le_add_of_nonneg_right (by positivity))
    exact (N.compareAdd π (pow_nonneg hr k) ih H h x).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (gap x hx) (pow_nonneg hr k)) _)

theorem reachLimit {H : ℕ} {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1)
    (gap : ∀ x, N.v x ≠ 1 → N.V H x ≤ r) (h : List S) (x : S) :
    Tendsto (fun k => N.hit N.greedy (k*H) h x) atTop (𝓝 (N.v x)) := by
  have hh : Tendsto (fun k : ℕ => N.v x - r^k) atTop (𝓝 (N.v x)) := by
    simpa using (tendsto_const_nhds (x := N.v x)).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr h1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
    (fun k => sub_le_iff_le_add.mpr
      ((N.lifeGreedy _ _ _).trans (N.blocks _ hr gap k h x)))
    (fun k => (N.hitBounds _ _ _ _).2)

end RenewableSelfRevision.HistoricalDynamics.Network
