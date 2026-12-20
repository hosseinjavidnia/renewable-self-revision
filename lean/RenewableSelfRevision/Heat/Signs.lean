import RenewableSelfRevision.Heat.Grid

/-! Initial stock affects the cumulative use from time zero. All other
interval constraints are independent of that initial stock. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Markov Markov.Law RobinPass Reserve Coefficient

theorem signs (N i : ℕ) (v : List Bool) :
    safe N i (v.map (Y ())) ↔
      (∀ n : ℕ, n ≤ v.length → (i:ℝ) + Q.partialSum Y () v n ≤ N) ∧
      ∀ m n : ℕ, m ≤ n → n ≤ v.length →
        Q.partialSum Y () v n - Q.partialSum Y () v m ≤ N := by
  let z := v.map (Y ())
  rw [← safe_iff]
  constructor
  · intro h
    constructor
    · intro n _
      rw [prefix_sum]
      exact ((run_le (Nat.cast_nonneg i) _ _).mp
        (h (z.take n) (z.drop n) (List.take_append_drop ..).symm)).1
    · intro a b he
      obtain ⟨hl,hr⟩ := ((run_le (Nat.cast_nonneg i) _ _).mp (h a b he))
      exact (run_le le_rfl _ _).mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) i],hr⟩
  · rintro ⟨h,h'⟩ a b he
    have hl : a.length ≤ v.length := by simpa using
      (show a.length ≤ (v.map (Y ())).length by rw [he,List.length_append]; omega)
    rw [run_le (Nat.cast_nonneg i)]
    refine ⟨?_,((run_le le_rfl _ _).mp (h' a b he)).2⟩
    simpa [prefix_sum,he] using h a.length hl

variable {N : ℕ} {σ w τ x : ℝ} (v : List Bool)

def trace (σ w : ℝ) (N : ℕ) (v : List Bool) (t : Time τ) :=
  Wiener.project (σ • X) τ (Q.scaledPath Y () τ (clock σ w N) v) t ()

theorem trace_line (hs : 0 < σ) (hw : 0 < w) (hN : 0 < N) (t : Time τ) :
    trace σ w N v t = w/N * Q.line Y () v ((clock σ w N)^2*(t:ℝ)) := by
  change σ * ((clock σ w N)⁻¹ * Q.line Y () v _) = _
  rw [← mul_assoc,show σ * (clock σ w N)⁻¹ = w/N by unfold clock; field_simp]

theorem trace_cut (hs : 0 < σ) (hw : 0 < w) (hN : 0 < N) (t : Time τ) {n : ℕ}
    (ht : (clock σ w N)^2*(t:ℝ) = n) :
    trace σ w N v t = w/N * Q.partialSum Y () v n := by
  rw [trace_line v hs hw hN,ht,line_at_nat]

def index (σ w : ℝ) (N : ℕ) (t : Time τ) := ⌊(clock σ w N)^2 * (t:ℝ)⌋₊

theorem trace_floor (hs : 0 < σ) (hw : 0 < w) (hN : 0 < N) (t : Time τ) :
    |trace σ w N v t - w/N * Q.partialSum Y () v (index σ w N t)| ≤ w/N := by
  rw [trace_line v hs hw hN,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < w/N)]
  exact mul_le_of_le_one_right (by positivity) (Q.line_floor step_bound zero_le_one () v
    (mul_nonneg (sq_nonneg _) t.property.1))

theorem site_bounds (hx : 0 ≤ x) (hw : 0 < w) (hN : 0 < N) :
    w/N * site x w N ≤ x ∧ x ≤ w/N * site x w N + w/N := by
  have he : w/N * (N*(x/w)) = x := by field_simp
  constructor
  · exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)*(x/w)))
      (by positivity : 0 ≤ w/N)).trans_eq he
  · have hl := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (N*(x/w))).le
      (by positivity : 0 ≤ w/N)
    rwa [he,mul_add,mul_one] at hl

end RenewableSelfRevision.Heat
