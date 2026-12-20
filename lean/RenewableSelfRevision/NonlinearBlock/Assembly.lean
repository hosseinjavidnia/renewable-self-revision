import RenewableSelfRevision.NonlinearBlock.Prefix
import RenewableSelfRevision.NonlinearBlock.Price

/-! A finite, paid certificate for every horizon, including the final
partial block. The Markov chain can finish in any accessible mode. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

open Lower Reserve Markov.Law
variable (R : Book S A κ)
  (L : ι → S → A → List ℝ) (P : E →L[ℝ] V)
  (W : Set C(Wiener.Time T,E))
  {F : ℝ → ℝ → S → List A → Prop} {p : S → List A → ℝ}
  {base D₀ K₀ r c : ℝ}

omit [Fintype κ] [Fintype ι] in
theorem finite_test (ht : 0 < T) (hB : 0 < B) (hd : 0 < d)
    (hw : witnesses Q o Y R W G B d)
    (hs : ∀ i w, Q.checks L B i w → ∀ x, holds B x →
      (∀ j, funded B (B-x j) (Q.book (L j) i w)) ∧ holds B (Q.balances L x i w))
    (hf : sufficient Q Y R L P G F B (d/2)) :
    ∃ a b' : ℝ, 0 < a ∧ 0 ≤ b' ∧ ∀ ε : ℝ, 0 < ε →
      ∀ k n : ℕ, 0 < k → n ≤ k*horizon T B → k*horizon T B ≤ n+horizon T B →
      ∀ r : ℝ, a*r+b' ≤ n*ε → ∀ (i : S) (x : Unit),
      selected Q (Q.correct o Y) L ht (lift W) P (trivialUpdate T) B r k (i,x) ≤
        Q.probability n i (F B ε i) := by
  let H : E →L[ℝ] ℝ := 0
  let pos := fun _ : Unit => (0:ℝ)
  have hm : moves Q o (Q.correct o Y) ht (lift W) (trivialUpdate T) pos H := by
    intro x w _ _ _
    simp [pos,H]
  have he : decomposes Q o Y H P P :=
    ⟨ContinuousLinearMap.id ℝ V,0,fun _ _ => by simp⟩
  obtain ⟨a,e,ha,hb,hcur⟩ := projected_bound Q o Y L ht (lift W) (trivialUpdate T) pos H P P
    hB hm (K:=0) le_rfl (fun _ => by simp [pos]) he
  refine ⟨a,e,ha,hb,?_⟩
  intro ε hε k n hp hn hn' r hr i x
  have heq : Q.probability n i (F B ε i) =
      Q.probability (k*horizon T B) i (fun w => F B ε i (w.take n)) := by
    have h := Q.expect_prefix n (k*horizon T B - n) i
      (fun w => if F B ε i w then (1:ℝ) else 0)
    rw [Nat.add_sub_of_le hn] at h
    exact h.symm
  rw [heq]
  refine dominates Q _ L ht _ P _ B r k (i,x) 0 _ ?_
  intro w h hmark
  rw [zero_add] at hmark
  have hl := h.length Q _ L _ _ B
  have hh := h.admissible Q _ L _ _ B
  have hu := ((Q.admissible_append i (w.take n) (w.drop n)).mp
    (by rw [List.take_append_drop]; exact hh)).1
  have hz : holds B (0 : ι → ℝ) := fun _ => ⟨le_rfl,div_nonneg hB.le (by norm_num)⟩
  refine hf ε hε i _ hu ?_ ?_ ?_
  · rw [List.length_take,hl,min_eq_left hn]
    exact (hcur k (i,x) w n r h (hl.trans_le hn') hmark).trans hr
  · simpa only [Pi.zero_apply,sub_zero] using
      paid_prefix Q L n (surplus_paid Q L _ _ hs h hz)
  · exact inside_prefix Q R n (combine Q o Y R L W hw h hp 0 ⟨le_rfl,fun _ => hd.le⟩).1

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ V]
omit [Fintype κ] in
theorem assemble (ht : 0 < T) (hd : 0 < d)
    (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (hp : normalization Q p F base D₀ K₀)
    (hw : ∀ᶠ B in atTop, witnesses Q o Y R W G B d)
    (hf : ∀ᶠ B in atTop, sufficient Q Y R L P G F B (d/2))
    (hW : IsOpen W) (hc : 0 < c)
    (hu : ∀ x z, c * Real.exp (‖z‖ / 2) ≤
      tubeWeight Q o (Q.correct o Y) ht (lift W) P x z)
    (hr : T*r < Real.log (c/2)) : Upper.OrderedLower p F base r := by
  have hs := selected_lower Q o (Q.correct o Y) L ht (lift W) P (trivialUpdate T)
    (Q.correct_centered o hy) hL (hW.preimage continuous_snd) hc hu
  have ht' := scale_margin (a:=1) zero_lt_one ht (r:=r) (c:=c) (by simpa using hr)
  simp only [div_one] at ht'
  filter_upwards [hw,hf,hs,ht',Upper.horizon_positive ht,Q.checks_restore L,
    eventually_gt_atTop (0:ℝ)] with B hwB hfB hsB htB hN hreset hB
  have h := finite_test Q o Y R L P W ht hB hd hwB (hreset B le_rfl) hfB
  obtain ⟨q,hq,hq'⟩ := squeeze hN htB
  exact restore Q p F hp hB (from_blocks Q F _ hN hc hsB h hq') hq

end RenewableSelfRevision.NonlinearBlock
