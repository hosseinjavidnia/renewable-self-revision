import RenewableSelfRevision.Heat.Orthogonal

/-! Exact finite series for the fair walk, including both boundaries and
all integer horizons. The killed site's value is zero even at time zero. -/
noncomputable section
namespace RenewableSelfRevision.Heat
open Real Finset RobinPass Markov Markov.Law Reserve
open scoped Classical

def coeff (N j : ℕ) :=
  (-1:ℝ)^j * cos (angle N j/2) / (d N * sin (angle N j/2))

def mode (N n i j : ℕ) := coeff N j * cos (angle N j)^n * basis N j i

def walk (N n i : ℕ) := Q.probability n () (fun w => safe N i (w.map (Y ())))

theorem coeff_eq {N j : ℕ} (hj : j ≤ N) :
    coeff N j = (∑ i ∈ range (N+1), basis N j i) * (2/d N) := by
  have ht := angle_pos N j
  have hs : 0 < sin (angle N j/2) := sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [angle_lt hj])
  have hd := d_pos N
  have he (i : ℕ) : cos ((2*i+1)*(angle N j/2)) = basis N j i := by
    unfold basis
    congr 1
    ring
  have h := odd_sum (N+1) (angle N j/2)
  simp_rw [he] at h
  have hz : 2*((N+1:ℕ):ℝ)*(angle N j/2) = π/2-angle N j/2+j*π := by
    have h' : angle N j * d N = k j := div_mul_cancel₀ _ hd.ne'
    unfold d k at h'
    rw [Nat.cast_succ]
    linarith
  rw [hz,sin_add_nat_mul_pi,sin_pi_div_two_sub] at h
  rw [coeff,← h]
  field_simp

theorem initial {N i : ℕ} (hi : i ≤ N) :
    ∑ j ∈ range (N+1), mode N 0 i j = 1 := by
  calc
    _ = ∑ j ∈ range (N+1), ∑ l ∈ range (N+1), basis N j i * basis N j l * (2/d N) := by
      refine sum_congr rfl fun j hj => ?_
      rw [mode,pow_zero,mul_one,coeff_eq (Nat.le_of_lt_succ (mem_range.mp hj)),
        ← sum_mul,← mul_sum]
      ring
    _ = ∑ l ∈ range (N+1), (if i=l then d N/2 else 0) * (2/d N) := by
      rw [sum_comm]
      refine sum_congr rfl fun l hl => ?_
      rw [← sum_mul,orthogonal hi (Nat.le_of_lt_succ (mem_range.mp hl))]
    _ = 1 := by
      rw [← sum_mul]
      simp only [sum_ite_eq,mem_range,Nat.lt_succ.mpr hi,if_true]
      have hd := d_pos N
      field_simp

theorem wall (N j : ℕ) : basis N j (N+1) = 0 := by
  have he : angle N j * ((↑(N+1:ℕ):ℝ) + 1/2) = π/2+j*π := by
    have h' : angle N j * d N = k j := div_mul_cancel₀ _ (d_pos N).ne'
    unfold d k at h'
    rw [Nat.cast_succ]
    linarith
  rw [basis,he,cos_add_nat_mul_pi,cos_pi_div_two,mul_zero]

theorem eigen (N j i : ℕ) :
    (basis N j (i+1) + basis N j (i-1))/2 = cos (angle N j) * basis N j i := by
  let z := angle N j * ((i:ℝ)+1/2)
  have he : basis N j (i+1) = cos (z+angle N j) := by
    unfold basis z
    congr 1
    push_cast
    ring
  have he' : basis N j (i-1) = cos (z-angle N j) := by
    unfold basis z
    cases i with
    | zero => rw [← cos_neg (angle N j * _)]; congr 1; norm_num; ring
    | succ i => congr 1; simp; ring
  rw [he,he',cos_add,cos_sub]
  change _ = _ * cos z
  ring

theorem walk_dead {N i : ℕ} (h : N < i) (n : ℕ) : walk N n i = 0 := by
  have hn (v : List Bool) : ¬ safe N i (v.map (Y ())) :=
    fun hu => (Nat.not_le.mpr h) (Nat.cast_le.mp (hu [] _ rfl))
  unfold walk probability
  simp only [if_neg (hn _)]
  exact Q.expect_const _ _ _

theorem walk_step {N i : ℕ} (hi : i ≤ N) (n : ℕ) :
    walk N (n+1) i = (walk N n (i+1) + walk N n (i-1))/2 := by
  have he : max (0:ℝ) (i+1) = i+1 := max_eq_right (by positivity)
  have he' : max (0:ℝ) (i+(-1)) = (↑(i-1):ℝ) := by
    cases i with
    | zero => norm_num
    | succ i => simp
  have hw : (i:ℝ) ≤ N := Nat.cast_le.mpr hi
  unfold walk probability
  rw [expect_succ,Fintype.sum_bool]
  simp only [List.map_cons,safe_cons,hw,true_and,Y,if_true,Bool.false_eq_true,if_false,he,he',
    Q,smul_eq_mul,Nat.cast_succ]
  ring

theorem walk_expansion {N i : ℕ} (hi : i ≤ N+1) (n : ℕ) :
    walk N n i = ∑ j ∈ range (N+1), mode N n i j := by
  induction n generalizing i with
  | zero =>
    rcases Nat.eq_or_lt_of_le hi with rfl|h
    · simp [walk_dead (Nat.lt_succ_self N),mode,wall]
    · rw [initial (Nat.le_of_lt_succ h),walk,probability,expect_zero]
      have he : safe N i [] := by
        intro u v e
        have h' := (List.nil_eq_append_iff.mp e).1
        rw [h',run]
        exact Nat.cast_le.mpr (Nat.le_of_lt_succ h)
      simp [he]
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl|h
    · simp [walk_dead (Nat.lt_succ_self N),mode,wall]
    rw [walk_step (Nat.le_of_lt_succ h),ih (by omega),ih (by omega),
      ← sum_add_distrib,Finset.sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [mode,mode,mode,pow_succ]
    have he := eigen N j i
    linear_combination coeff N j * cos (angle N j)^n * he

end RenewableSelfRevision.Heat
