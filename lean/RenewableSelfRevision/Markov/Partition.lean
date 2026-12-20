import RenewableSelfRevision.Markov.BlockWords
import RenewableSelfRevision.Markov.PathMeasure
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.NNReal.Basic

noncomputable section
namespace RenewableSelfRevision.Markov.Law
open Finset Filter Topology
open scoped NNReal InnerProductSpace
variable {S A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Law S A) (M : S → A → E) {t : ℕ → ℝ≥0}

def tick (t : ℕ → ℝ≥0) (k : ℕ) (B : ℝ) := horizon (t k) B

theorem tick_mono (ht : Monotone t) (B : ℝ) : Monotone (fun k => tick t k B) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ht h))
    (sq_nonneg _))

theorem tick_limit (t : ℕ → ℝ≥0) (k : ℕ) :
    Tendsto (fun B : ℝ => (tick t k B:ℝ) * B⁻¹^2) atTop (𝓝 (t k:ℝ)) := by
  have h : Tendsto (fun B : ℝ => B⁻¹^2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hl := (tendsto_const_nhds (x := (t k:ℝ))).sub h
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with B hB
    rw [inv_pow]
    have hn : B^2 * (t k:ℝ) < tick t k B + 1 := Nat.lt_floor_add_one _
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with B hB
    rw [inv_pow, ← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm (t k:ℝ)]
    exact Nat.floor_le (by positivity)

def chunk (t : ℕ → ℝ≥0) (x : ℕ → E) (k : ℕ) : (ℝ → ℕ) × E × ℝ :=
  (fun B => tick t (k+1) B - tick t k B, x k, (t (k+1):ℝ) - t k)

def chunks (t : ℕ → ℝ≥0) (x : ℕ → E) (n : ℕ) := (List.range n).map (chunk t x)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem chunk_limit (ht : Monotone t) (x : ℕ → E) (n : ℕ)
    (p) (hp : p ∈ chunks t x n) :
    Tendsto (fun B : ℝ => (p.1 B:ℝ)*B⁻¹^2) atTop (𝓝 p.2.2) := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hp
  refine ((tick_limit t (k+1)).sub (tick_limit t k)).congr fun B => ?_
  simp only [chunk,Nat.cast_sub (tick_mono ht B (Nat.le_succ k)),sub_mul]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem steps_snoc {ι : Type*} (B : ι) (w : List ((ι → ℕ) × E × ℝ))
    (p : (ι → ℕ) × E × ℝ) : steps B (w++[p]) = steps B w + p.1 B := by
  simp [steps]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem steps_ticks (ht : Monotone t) (hz : t 0 = 0) (x : ℕ → E) (n : ℕ) (B : ℝ) :
    steps B (chunks t x n) = tick t n B := by
  induction n with
  | zero => simp [steps,chunks,tick,horizon,hz]
  | succ n ih =>
    rw [chunks,List.range_succ,List.map_append,List.map_singleton,steps_snoc]
    exact (congrArg (· + (chunk t x n).1 B) ih).trans
      (Nat.add_sub_of_le (tick_mono ht B (Nat.le_succ n)))

theorem score_snoc {ι : Type*} (B : ι) (w : List ((ι → ℕ) × E × ℝ))
    (p : (ι → ℕ) × E × ℝ) (i : S) (v : List A) :
    Q.score M B (w++[p]) i v = Q.score M B w i v +
      ⟪Q.partialSum M i v (steps B w + p.1 B) - Q.partialSum M i v (steps B w),p.2.1⟫_ℝ := by
  obtain ⟨k,z,T⟩ := p
  induction w generalizing i v with
  | nil => simp [score,steps,partialSum,accumulated]
  | cons p w ih =>
    obtain ⟨n,y,U⟩ := p
    have split (m : ℕ) : Q.partialSum M i v (n B + m) = Q.partialSum M i v (n B) +
        Q.partialSum M (Q.last i (v.take (n B))) (v.drop (n B)) m := by
      unfold partialSum
      rw [← accumulated_append,← List.take_add]
    rw [List.cons_append,score,ih,score]
    change _ = _ + ⟪Q.partialSum M i v (n B + steps B w + k B) -
      Q.partialSum M i v (n B + steps B w),z⟫_ℝ
    rw [add_assoc (n B),split,split (steps B w),add_sub_add_left_eq_sub,add_assoc]

theorem score_ticks (ht : Monotone t) (hz : t 0 = 0) (x : ℕ → E)
    (n : ℕ) (B : ℝ) (i : S) (v : List A) :
    Q.score M B (chunks t x n) i v =
      ∑ k ∈ range n, ⟪Q.partialSum M i v (tick t (k+1) B) -
        Q.partialSum M i v (tick t k B), x k⟫_ℝ := by
  induction n with
  | zero => simp [score,chunks]
  | succ n ih =>
    rw [show chunks t x (n+1) = chunks t x n ++ [chunk t x n] by simp [chunks,List.range_succ],
        score_snoc,ih,sum_range_succ,steps_ticks ht hz]
    simp only [chunk,Nat.add_sub_of_le (tick_mono ht B (Nat.le_succ n))]

theorem score_prefix {ι : Type*} (B : ι) (w : List ((ι → ℕ) × E × ℝ)) (i : S) (v : List A) :
    Q.score M B w i (v.take (steps B w)) = Q.score M B w i v := by
  induction w generalizing i v with
  | nil => rfl
  | cons p w ih =>
    obtain ⟨n,x,t⟩ := p
    change Q.score M B _ i (v.take (n B + steps B w)) = _
    rw [score,score,List.take_take,min_eq_left (Nat.le_add_right ..),List.drop_take,
      Nat.add_sub_cancel_left,ih]

end RenewableSelfRevision.Markov.Law
