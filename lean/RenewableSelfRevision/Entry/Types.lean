import RenewableSelfRevision.Entry.Flow

/-! Exact upper bound for a type class by reweighting its words
with their own conditional edge frequencies. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry.Graph
open Filter Finset Real Markov
open scoped Topology Classical
variable {S E : Type*} [Fintype E] (G : Graph S E)

def freq (w : List E) (e : E) := count w e / w.length
def code (n : ℕ) (w : List E) (e : E) : Fin (n+1) :=
  ⟨min (tally w e) n,Nat.lt_succ_of_le (min_le_right _ _)⟩

omit [Fintype E] in
theorem code_val {n : ℕ} {w : List E} (hw : w.length = n) (e : E) :
    (code n w e).val = tally w e := min_eq_left (hw ▸ List.count_le_length ..)

omit [Fintype E] in
theorem code_count {n : ℕ} {w v : List E} (hw : w.length = n) (hv : v.length = n)
    (h : code n w = code n v) : count w = count v := by
  funext e
  rw [count,count,←code_val hw e,←code_val hv e,h]

omit [Fintype E] in
theorem freq_nn (w : List E) (e : E) : 0 ≤ freq w e :=
  div_nonneg (count_nn w e) (Nat.cast_nonneg _)

omit [Fintype E] in
theorem freq_bound (w : List E) (e : E) : freq w e ≤ 1 :=
  div_le_one_of_le₀ (count_bound w e) (Nat.cast_nonneg _)

theorem freq_simplex (w : List E) (hw : 0 < w.length) : Simplex (freq w) := by
  refine ⟨freq_nn _,?_⟩
  rw [show (∑ e, freq w e) = (∑ e, count w e) / w.length from (sum_div ..).symm,
    count_sum,div_self (by positivity : (w.length : ℝ) ≠ 0)]

omit [Fintype E] in
theorem freq_pos (w : List E) (e : E) : 0 < freq w e ↔ e ∈ w := by
  by_cases hw : 0 < w.length
  · rw [freq,div_pos_iff_of_pos_right (by positivity : (0:ℝ) < w.length),count_pos]
  · have hh := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hw)
    simp [hh,freq]

theorem total_le_one (q : E → ℝ) (hq : ∀ e, 0 ≤ q e) (h : ∀ i, G.out q i ≤ 1)
    (n : ℕ) (i : S) :
    ∑ w ∈ histories E n, (if G.valid i w then product q w else 0) ≤ 1 := by
  induction n generalizing i with
  | zero => simp [histories,valid,product]
  | succ n ih =>
    have inj : Function.Injective (fun t : E × List E => t.1 :: t.2) := by
      rintro ⟨a,v⟩ ⟨b,w⟩ h0
      simpa using h0
    rw [histories,sum_image inj.injOn,sum_product]
    refine le_trans ?_ (h i)
    apply sum_le_sum
    intro e _
    by_cases he : G.src e = i
    · simp only [valid,he,true_and,if_true,show ∀ w, product q (e::w) = q e * product q w
        from fun w => rfl,← mul_ite_zero,← mul_sum]
      exact mul_le_of_le_one_right (hq e) (ih _)
    · simp [valid,he]

theorem log_ratio (x : E → ℝ) (hx : ∀ e, 0 ≤ x e)
    (w : List E) (hw : ∀ e ∈ w, 0 < x e) :
    log (product G.p w) - log (product (G.prob x) w) =
      ∑ e, count w e * G.score x e := by
  rw [log_product G.p (fun e => (G.pos e).le) w (fun e _ => G.pos e),
    log_product _ (G.prob_nn x hx) w (fun e he => (G.prob_pos x hx e).mpr (hw e he))]
  simp only [score,mul_sub,sum_sub_distrib]

variable [Fintype S]

theorem type_cost (w : List E) (hw : 0 < w.length) :
    product G.p w = exp (w.length * G.entropy (freq w)) * product (G.prob (freq w)) w := by
  have hh (e : E) (he : e ∈ w) := (freq_pos w e).mpr he
  have hp := (product_pos_iff _ (G.prob_nn _ (freq_nn w)) w).mpr
    (fun e he => (G.prob_pos _ (freq_nn w) e).mpr (hh e he))
  apply (log_injOn_pos (G.product_pos w) (mul_pos (exp_pos _) hp))
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp,← sub_eq_iff_eq_add,
    G.log_ratio _ (freq_nn w) w hh]
  change _ = _ * (_ + _ - _)
  rw [← objective_eq G _ (freq_nn w),objective,mul_sum]
  exact sum_congr rfl fun e _ => by
    rw [←mul_assoc,freq,mul_div_cancel₀ _ (by positivity : (w.length : ℝ) ≠ 0)]

def contains (i : S) (n : ℕ) (F : List E → Prop) :=
  (histories E n).filter (fun w => G.valid i w ∧ F w)

theorem type_upper (i : S) (n : ℕ) (hn : 0 < n) (F : List E → Prop) (b : ℝ)
    (hb : ∀ w ∈ G.contains i n F, G.entropy (freq w) ≤ b)
    (u : E → Fin (n+1)) :
    ∑ w ∈ G.contains i n F with code n w = u, product G.p w ≤ exp (n*b) := by
  let L := (G.contains i n F).filter (fun w => code n w = u)
  by_cases he : L.Nonempty
  · obtain ⟨v,hv⟩ := he
    have hv' : v.length = n := (mem_histories ..).mp (mem_filter.mp (mem_filter.mp hv).1).1
    let q := G.prob (freq v)
    have hq := G.prob_nn _ (freq_nn v)
    have ht : ∑ w ∈ L, product q w ≤ 1 := by
      refine le_trans ?_ (G.total_le_one q hq (G.substochastic _) n i)
      have hi : L ⊆ histories E n := fun w h => (mem_filter.mp (mem_filter.mp h).1).1
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hi ?_)
      · exact sum_le_sum fun w hw => by rw [if_pos (mem_filter.mp (mem_filter.mp hw).1).2.1]
      · intro w _ _
        split
        · exact product_nn _ hq w
        · exact le_rfl
    refine le_trans ?_ (mul_le_of_le_one_right (exp_pos (n*b)).le ht)
    rw [mul_sum]
    refine sum_le_sum fun w hw => ?_
    have hw' := (mem_histories ..).mp (mem_filter.mp (mem_filter.mp hw).1).1
    have hf : freq w = freq v := by
      funext a
      rw [freq,freq,hw',hv',code_count hw' hv' ((mem_filter.mp hw).2.trans (mem_filter.mp hv).2.symm)]
    rw [G.type_cost w (hw'.symm ▸ hn),hw',hf]
    exact mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb v (mem_filter.mp hv).1) (Nat.cast_nonneg _)))
      (product_nn _ hq w)
  · change (∑ w ∈ L, product G.p w) ≤ _
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
    exact (exp_pos _).le

theorem all_types (i : S) (n : ℕ) (hn : 0 < n) (F : List E → Prop) (b : ℝ)
    (hb : ∀ w ∈ G.contains i n F, G.entropy (freq w) ≤ b) :
    ∑ w ∈ G.contains i n F, product G.p w ≤ ((n:ℝ)+1)^Fintype.card E * exp (n*b) := by
  rw [← Finset.sum_fiberwise _ (code n)]
  refine (sum_le_sum (fun u _ => G.type_upper i n hn F b hb u)).trans_eq ?_
  simp

end RenewableSelfRevision.Entry.Graph
