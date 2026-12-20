import RenewableSelfRevision.Transport.Criterion
import RenewableSelfRevision.Upper.Rates

/-! Shrinking tolerance outside the capacity supremum, with exact
finite-horizon comparison and exponentially rare omitted mass. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Sensitivity
open Markov Markov.Law Filter Finset Perron Perron.Block Real
open scoped Topology Classical
variable {S A : Type*} [Fintype A] [Fintype S] [Nonempty S] (M : Block S A)
  (J : S → A → ℝ) (o : S) (t : ℝ)

def total (w : List A) := M.eigen.law.accumulated J o w

def window (r ε : ℝ) (w : List A) : Prop :=
  |total M J o w - w.length*r| ≤ w.length*ε

def lowerWindow (r ε : ℝ) (w : List A) : Prop :=
  w.length*(r-ε) ≤ total M J o w

theorem total_tilt (w : List A) :
    total (M.tilt J t) J o w = total M J o w := by
  induction w generalizing o with
  | nil => rfl
  | cons a w ih => exact congrArg (J o a + ·) (ih (M.dest o a))

theorem total_neg (w : List A) : total M (-J) o w = -total M J o w := by
  induction w generalizing o with
  | nil => simp [total,accumulated]
  | cons a w ih =>
    change -J o a + total M (-J) (M.dest o a) w =
      -(J o a + total M J (M.dest o a) w)
    rw [ih,neg_add]

theorem localMean_neg : M.localMean (-J) o = - M.localMean J o := by
  have he : M.eigen.law.row (-J) = - M.eigen.law.row J := by
    funext j
    simp [row,sum_neg_distrib]
  rw [localMean,localMean,he,map_neg]

theorem mass_union (F G H : List A → Prop) (n : ℕ)
    (hi : ∀ w, List.length w = n → F w → G w ∨ H w) :
    M.mass o F n ≤ M.mass o G n + M.mass o H n := by
  simp only [mass,sum_filter,←sum_add_distrib]
  refine sum_le_sum fun w hw => ?_
  have h := hi w ((mem_histories ..).mp hw)
  have hn := M.weight_nn o w
  split_ifs <;> first | linarith | tauto

theorem rare_outside {ε : ℝ} (he : 0 < ε) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ n : ℕ,
      M.mass o (fun w => ¬ window M J o (M.localMean J o) ε w) n ≤
      C * M.eigen.root^n * exp (-d*n) := by
  let r := M.localMean J o
  obtain ⟨C,c,hC,hc,h⟩ := M.rare_low_current J o (r := r-ε) (sub_lt_self _ he)
  obtain ⟨D,d,hD,hd,k⟩ := M.rare_low_current (-J) o (r := -r-ε)
    (by rw [localMean_neg]; exact sub_lt_self _ he)
  let L (w : List A) := total M J o w ≤ (r-ε)*w.length
  let U (w : List A) := total M (-J) o w ≤ (-r-ε)*w.length
  refine ⟨C+D,min c d,by linarith,lt_min hc hd,?_⟩
  intro n
  apply le_trans (mass_union M o _ L U n ?_)
  · have hl : M.mass o L n ≤ C*M.eigen.root^n*exp (-c*n) := by
      apply h o n _ (fun _ hw => (mem_histories ..).mp (mem_filter.mp hw).1)
      intro w hw _
      rw [← (mem_histories ..).mp (mem_filter.mp hw).1]
      exact (mem_filter.mp hw).2
    have hu : M.mass o U n ≤ D*M.eigen.root^n*exp (-d*n) := by
      apply k o n _ (fun _ hw => (mem_histories ..).mp (mem_filter.mp hw).1)
      intro w hw _
      rw [← (mem_histories ..).mp (mem_filter.mp hw).1]
      exact (mem_filter.mp hw).2
    rw [add_mul,add_mul]
    have hn := pow_nonneg M.eigen.pos.le n
    exact add_le_add (hl.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _)))
      (mul_nonneg (zero_le_one.trans hC) hn)))
      (hu.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _)))
      (mul_nonneg (zero_le_one.trans hD) hn)))
  · intro w _ hw
    unfold L U r
    rw [total_neg]
    unfold window at hw
    rw [abs_le,not_and_or] at hw
    rcases hw with hh | hh
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

theorem tilted_outside {ε : ℝ} (he : 0 < ε) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ n : ℕ,
      (M.tilt J t).mass o (fun w => ¬ window M J o ((M.tilt J t).localMean J o) ε w) n ≤
      C * exp (n * (M.pressure J t - d)) := by
  obtain ⟨C,d,hC,hd,h⟩ := rare_outside (M.tilt J t) J o he
  refine ⟨C,d,hC,hd,?_⟩
  intro n
  specialize h n
  simp_rw [window,total_tilt] at h
  rw [pressure,mul_sub,sub_eq_add_neg,exp_add,exp_nat_mul,exp_log (M.tilt J t).eigen.pos,
    ← mul_assoc,mul_comm (n:ℝ) d,← neg_mul]
  exact h

def rate := (M.tilt J t).localMean J o
def base := M.pressure J t - t * rate M J o t

def Selects (H : ℝ → List A → Prop) : Prop :=
  (∀ ε η, 0 < ε → ε ≤ η → ∀ w, H ε w → H η w) ∧
  ∀ ε : ℝ, 0 < ε → ∀ w,
    (window M J o (rate M J o t) ε w → H ε w) ∧
    (H ε w → w.length*(t * rate M J o t - |t| * ε) ≤ t * total M J o w)

theorem scalar_error {r ε : ℝ} {w : List A} (h : window M J o r ε w) :
    w.length*(t*r - |t| * ε) ≤ t * total M J o w ∧
    t * total M J o w ≤ w.length*(t*r + |t| * ε) := by
  have hh := mul_le_mul_of_nonneg_left h (abs_nonneg t)
  rw [← abs_mul,abs_le] at hh
  constructor <;> linarith

theorem selects_center : Selects M J o t (window M J o (rate M J o t)) := by
  refine ⟨fun _ _ _ h w hw => le_trans hw
    (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg w.length)),?_⟩
  exact fun _ _ _ => ⟨id,fun h => (scalar_error M J o t h).1⟩

theorem selects_lower (ht : 0 ≤ t) :
    Selects M J o t (lowerWindow M J o (rate M J o t)) := by
  refine ⟨fun _ _ _ h w hw => le_trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (Nat.cast_nonneg w.length)) hw,?_⟩
  intro ε _ w
  unfold window lowerWindow
  rw [abs_le,abs_of_nonneg ht]
  constructor
  · intro h
    linarith [h.1]
  · intro h
    linarith [mul_le_mul_of_nonneg_left h ht]

theorem selects_below {r : ℝ} (hr : r ≤ M.localMean J o) :
    Selects M J o 0 (lowerWindow M J o r) := by
  refine ⟨fun _ _ _ h w hw => le_trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (Nat.cast_nonneg w.length)) hw,?_⟩
  intro ε _ w
  unfold window lowerWindow rate
  rw [M.tilt_zero,abs_le]
  exact ⟨fun h => by linarith [h.1,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg w.length)],
    fun _ => by simp⟩

theorem selected_upper {H : ℝ → List A → Prop} (h : Selects M J o t H)
    (F : List A → Prop) {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    M.mass o (fun w => F w ∧ H ε w) n ≤
      exp (-(n:ℝ)*(t*rate M J o t - |t| * ε)) * (M.tilt J t).mass o F n := by
  simp only [mass,sum_filter,mul_sum]
  refine sum_le_sum fun w hw => ?_
  split_ifs with h1 h2 h2
  · rw [tilt_weight,mul_left_comm,← exp_add]
    apply le_mul_of_one_le_right (M.weight_nn o w)
    apply one_le_exp_iff.mpr
    rw [← (mem_histories ..).mp hw,neg_mul]
    change 0 ≤ _ + t * total M J o w
    linarith [(h.2 ε he w).2 h1.2]
  · exact (h2 h1.1).elim
  · exact mul_nonneg (exp_pos _).le ((M.tilt J t).weight_nn o w)
  · simp

theorem selected_lower {H : ℝ → List A → Prop} (h : Selects M J o t H)
    (F : List A → Prop) {ε : ℝ} (he : 0 < ε) (n : ℕ) :
    (M.tilt J t).mass o F n ≤
      exp (n*(t*rate M J o t + |t| * ε)) * M.mass o (fun w => F w ∧ H ε w) n +
      (M.tilt J t).mass o (fun w => ¬ window M J o (rate M J o t) ε w) n := by
  let G := fun w => F w ∧ window M J o (rate M J o t) ε w
  refine le_trans (mass_union (M.tilt J t) o F G _ n (fun w _ hw =>
    or_iff_not_imp_right.mpr fun h' => ⟨hw,not_not.mp h'⟩)) (add_le_add ?_ le_rfl)
  simp only [mass,sum_filter,mul_sum]
  refine sum_le_sum fun w hw => ?_
  split_ifs with h1 h2 h2
  · rw [tilt_weight,mul_comm (exp _),← (mem_histories ..).mp hw]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (scalar_error M J o t h1.2).2)
      (M.weight_nn o w)
  · exact (h2 ⟨h1.1,(h.2 ε he w).1 h1.2⟩).elim
  · exact mul_nonneg (exp_pos _).le (M.weight_nn o w)
  · simp

end RenewableSelfRevision.Sensitivity
