import RenewableSelfRevision.Service.Rows
import RenewableSelfRevision.Lower.Test

/-! Extend each horizon to a whole number of accepted blocks, retaining
the original prefix. This includes the empty prefix and uses no eventual
threshold in the number of blocks. -/
noncomputable section
namespace RenewableSelfRevision.Service
open Markov Markov.Law Coefficient Lower Reserve
open scoped Classical
variable {S A κ ι X E : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : κ → S → A → List ℝ)
  {T : ℝ} (ht : 0 < T) {B C B' K d γ : ℝ}
  (G : Set (X × C(Time T,E))) (update : X → C(Time T,E) → X)
  (R : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  (start : X → ι → ℝ) {D : Set (ι → ℝ)}
  {P : ℝ → S → List A → Prop}

set_option maxHeartbeats 600000 in
theorem unmarked_prefix (hc : Convex ℝ D) (hg : Downward D) (hb : (fun _ => γ) ∈ D)
    (hu : ∀ g ∈ D, ∀ j, g j ≤ 1) (hk : Q.Bounds o Y R ℓ K)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hC : 0 < C) (hcb : C ≤ B') (hB : B' ≤ B) (hs : C*d+5*K ≤ (B'-C)*γ)
    (hs' : ∀ i w, Q.checks L C i w → ∀ x, holds B x →
      (∀ j, funded B (B-x j) (Q.book (L j) i w)) ∧ holds B (Q.balances L x i w))
    (hstart : ∀ x, 0 ≤ start x) (hw : witnesses Q o Y ht G update ℓ start D d)
    (hf : sufficient Q Y L (0 : E →L[ℝ] ℝ) R D (fun B _ => P B) B B')
    (hN : 0 < horizon T C) (n : ℕ) (i : S) (x : X) :
    selected Q (Q.correct o Y) L ht G (0 : E →L[ℝ] ℝ) update C 0
      (Lower.count (horizon T C) n) (i,x) ≤ Q.probability n i (P B i) := by
  let k := Lower.count (horizon T C) n
  have hp : 0 < k := Nat.succ_pos _
  have hn := count_ge hN n
  have heq : Q.probability n i (P B i) =
      Q.probability (k*horizon T C) i (fun w => P B i (w.take n)) := by
    have h := Q.expect_prefix n (k*horizon T C - n) i
      (fun w => if P B i w then (1:ℝ) else 0)
    rw [Nat.add_sub_of_le hn] at h
    exact h.symm
  rw [heq]
  refine dominates Q _ L ht G (0 : E →L[ℝ] ℝ) update C 0 k (i,x) 0 _ ?_
  intro w h _
  have hh := h.admissible Q _ L G update C
  have ha := ((Q.admissible_append i (w.take n) (w.drop n)).mp
    (by rw [List.take_append_drop]; exact hh)).1
  have hcrit := step_prefix Q R n (critical_steps Q o Y L ht G update R ℓ start hc hg hb
    hk he hC hcb hs hw h hp (Q.inherits_full o Y R ℓ hk hC.le (hstart x) i))
  have hnB := hC.le.trans hcb
  have hzB : holds B (0 : κ → ℝ) := fun _ => ⟨le_rfl,div_nonneg (hnB.trans hB) (by norm_num)⟩
  refine hf 1 one_pos i _ ha (by simp) ?_ ?_ hcrit
  · simpa only [Pi.zero_apply,sub_zero] using
      paid_prefix Q L n (surplus_paid Q L G update hs' h hzB)
  · have hbnd : ∀ y, inRegion D B' y → ∀ j, y j ≤ B := by
      rintro y ⟨g,hg,h⟩ j
      rw [h j]
      exact (mul_le_of_le_one_right hnB (hu g hg j)).trans hB
    simpa only [Pi.zero_apply,sub_zero] using Q.everyStep_funded R hbnd le_rfl hcrit

theorem finite_penalty {ρ r : ℝ} {N : ℕ} (hρ : 0 < ρ) (hr : r ≤ 0)
    (hcost : N*r < Real.log ρ) (n : ℕ) :
    ρ * Real.exp (n*r) ≤ ρ ^ Lower.count N n := by
  have hd : (↑(n/N) : ℝ) * N ≤ n := by exact_mod_cast Nat.div_mul_le_self n N
  have h := mul_le_mul_of_nonpos_right hd hr
  have h' := mul_le_mul_of_nonneg_left hcost.le (Nat.cast_nonneg (α:=ℝ) (n/N))
  conv_lhs => lhs; rw [← Real.exp_log hρ]
  conv_rhs => lhs; rw [← Real.exp_log hρ]
  rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp,Lower.count,Nat.cast_succ]
  linarith

end RenewableSelfRevision.Service
