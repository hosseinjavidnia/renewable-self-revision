import RenewableSelfRevision.Shortfall.Row
import RenewableSelfRevision.Leak.Stroke
import RenewableSelfRevision.Lower.Horizon

/-! Repeated words use the actual terminal state, also at joins. -/
noncomputable section
namespace RenewableSelfRevision.Shortfall
open Coefficient Set Filter Topology
open scoped RealInnerProductSpace Classical
open Markov Markov.Law RobinPass MeasureTheory
variable {ℓ a δ B t m c r d μ : ℝ} {G : Set C(Time t,ℝ)}

theorem finish_nn {x : ℝ} (hx : 0 ≤ x) (w : List Bool) :
    0 ≤ Leak.finish ℓ B x w := by
  induction w generalizing x with
  | nil => exact hx
  | cons u v ih => exact ih Leak.stroke_nn

def Ticket (ℓ a B m μ r : ℝ) (k : ℕ) (x y : ℝ) (w : List Bool) :=
  (w ≠ [] → Leak.Safe ℓ a B x w) ∧ -r ≤ y + B⁻¹*Q.accumulated Y () w + k*(m-μ)

theorem join_ticket {k : ℕ} {u : Lower.Letters Bool t B} {w : List Bool}
    {x y : ℝ} (hs : Leak.Safe ℓ a B x u.val)
    (h : Ticket ℓ a B m μ r k (Leak.finish ℓ B x u.val) (y+(mark t B m u-μ)) w) :
    Ticket ℓ a B m μ r (k+1) x y (u.val++w) := by
  constructor
  · intro _
    apply (Leak.Safe.append ..).mpr
    refine ⟨hs,?_⟩
    by_cases hw : w = []
    · rw [hw,Leak.Safe]
      exact hs.last
    exact h.1 hw
  · rw [accumulated_append,Nat.cast_succ]
    exact h.2.trans_eq (by
      rw [mark,show Q.last () u.val = () from rfl]
      ring)

theorem accepted_words (hw : ∀ w : List Bool, w.length = horizon t B → Q.scaledPath Y () t B w ∈ G →
      ∀ x : ℝ, 0 ≤ x → x ≤ d → Leak.Safe ℓ a B x w ∧ Leak.finish ℓ B x w ≤ d)
    (m μ r : ℝ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxd : x ≤ d) (y : ℝ) :
    windowMass (fun _ _ => ()) (fun _ => mass G B)
      (fun _ w => mark t B m w - μ) r k () y ≤
        Q.probability (k*horizon t B) () (Ticket ℓ a B m μ r k x y) := by
  induction k generalizing x y with
  | zero =>
    rw [windowMass,probability,zero_mul,expect_zero]
    split
    next hy =>
      have hh : Ticket ℓ a B m μ r 0 x y [] := by
        simpa [Ticket,accumulated] using (abs_le.mp (show |y| ≤ r from hy)).1
      rw [if_pos hh]
    next => split <;> norm_num
  | succ k ih =>
    rw [windowMass,probability,Nat.succ_mul,add_comm,expect_split,Law.expect]
    conv_rhs => rw [← Finset.sum_attach]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [smul_eq_mul,mass]
    split
    next hu =>
      obtain ⟨hs,hd⟩ := hw u.val ((mem_histories ..).mp u.property) hu x hx hxd
      apply mul_le_mul_of_nonneg_left _ (Q.weightPath_nn ..)
      apply le_trans (ih (finish_nn hx u.val) hd (y+(mark t B m u-μ)))
      exact Q.probability_mono (fun _ _ h => join_ticket hs h)
    next =>
      rw [zero_mul]
      apply mul_nonneg (Q.weightPath_nn ..)
      unfold Law.expect
      exact Finset.sum_nonneg fun _ _ => mul_nonneg (Q.weightPath_nn ..)
        (by dsimp only; split <;> norm_num)


theorem blocks_charge {N k n : ℕ} (hN : 0 < N) (hn : n ≤ k*N) (hn' : k*N ≤ n+N)
    (m : ℝ) : (k:ℝ)*m ≤ n*(m/N) + |m| := by
  have hp : (0:ℝ) < N := by exact_mod_cast hN
  have hh : 0 ≤ (k:ℝ)*N-n := sub_nonneg.mpr (by exact_mod_cast hn)
  have he : (k:ℝ)*N-n ≤ N := by
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast hn'
  have hu := (mul_le_mul_of_nonneg_left (le_abs_self m) hh).trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ hp]
  linarith

theorem suffix_charge {N n : ℕ} {w : List Bool} (hn : w.length ≤ n+N) :
    Q.accumulated Y () w ≤ Q.accumulated Y () (w.take n) + N := by
  have hl : (w.drop n).length ≤ N := by rw [List.length_drop]; omega
  have he := Lower.tail_charge Q Y (ContinuousLinearMap.id ℝ ℝ) step_bound
    (Q.last () (w.take n)) (w.drop n)
  have hh : Q.accumulated Y () w =
      Q.accumulated Y () (w.take n) + Q.accumulated Y (Q.last () (w.take n)) (w.drop n) := by
    rw [← accumulated_append,List.take_append_drop]
  rw [hh]
  apply add_le_add_left
  rw [ContinuousLinearMap.id_apply,Real.norm_eq_abs,mul_one] at he
  exact (le_abs_self _).trans (he.trans (Nat.cast_le.mpr hl))

theorem prefix_budget {N k n : ℕ} (hN : 0 < N) (hB : 0 < B) (hμ : 0 ≤ μ)
    (hn : n ≤ k*N) (hn' : k*N ≤ n+N)
    (hr : r + (|m| + N/B) ≤ n*(δ/B^2 - m/N)) {w : List Bool}
    (hw : w.length = k*N) (ht : Ticket ℓ a B m μ r k 0 0 w) (hk : 0 < k) :
    Leak.test ℓ a B δ () (w.take n) := by
  have hs := ht.1 (fun h => by
    have hh := Nat.mul_pos hk hN
    rw [h,List.length_nil] at hw
    omega)
  constructor
  · have hh := (Leak.Safe.append 0 (w.take n) (w.drop n)).mp (by rwa [List.take_append_drop])
    exact hh.1
  · have hv := mul_le_mul_of_nonneg_left (suffix_charge (hw.trans_le hn')) (inv_nonneg.mpr hB.le)
    have hu := blocks_charge hN hn hn' m
    have he := ht.2
    rw [List.length_take,min_eq_left (hn.trans_eq hw.symm)]
    apply le_of_mul_le_mul_left _ (inv_pos.mpr hB)
    rw [mul_neg,← div_eq_inv_mul,div_div,← sq]
    rw [div_eq_inv_mul (N:ℝ)] at hr
    rw [mul_sub] at hr
    rw [show (n:ℝ)*(δ/B^2)=δ*n/B^2 from by ring] at hr
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hμ]



theorem prefix_lower (hd : 0 ≤ d)
    (hw : ∀ w : List Bool, w.length = horizon t B → Q.scaledPath Y () t B w ∈ G →
      ∀ x : ℝ, 0 ≤ x → x ≤ d → Leak.Safe ℓ a B x w ∧ Leak.finish ℓ B x w ≤ d)
    (hB : 0 < B) (hN : 0 < horizon t B) (hμ : 0 ≤ μ)
    {k n : ℕ} (hk : 0 < k) (hn : n ≤ k*horizon t B) (hn' : k*horizon t B ≤ n+horizon t B)
    (hr : r + (|m| + horizon t B / B) ≤ n*(δ/B^2 - m/horizon t B)) :
    repeatedMass (mass G B) (mark t B m) μ r k ≤
      Q.probability n () (Leak.test ℓ a B δ ()) := by
  apply le_trans (accepted_words hw m μ r k le_rfl hd 0)
  rw [probability,probability,← Q.expect_prefix n (k*horizon t B-n) (),
    Nat.add_sub_of_le hn]
  exact Q.probability_mono (P:=Ticket ℓ a B m μ r k 0 0)
    (R:=fun w => Leak.test ℓ a B δ () (w.take n))
    (fun _ hw' ht => prefix_budget hN hB hμ hn hn' hr hw' ht hk)

end RenewableSelfRevision.Shortfall
