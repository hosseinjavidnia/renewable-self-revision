import RenewableSelfRevision.Lower.Horizon

/-! Sufficient physical tests at a fixed scale. The caller must establish
all omitted lines and guards. This hypothesis explicitly requires every
physically attainable, qualifying history to count. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Finset Reserve Filter Topology
open scoped Classical
variable {S A κ ι X E U V W : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : κ → S → A → List ℝ)
  {T : ℝ} (ht : 0 < T) {B C B' K d γ b : ℝ}
  (G : Set (X × C(Time T,E))) (update : X → C(Time T,E) → X)
  (pos : X → U) (H : E →L[ℝ] U)
  (J : E →L[ℝ] V) (P : E →L[ℝ] W)
  (R : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  (start : X → ι → ℝ) {D : Set (ι → ℝ)}
  {F : ℝ → ℝ → S → List A → Prop}

/-- Exact empirical window with the original increments, all ordered payment
lists from full and joint readiness inside the inner test at every cut. -/
def sufficient (D : Set (ι → ℝ)) (F : ℝ → ℝ → S → List A → Prop) (B B' : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ i w, Q.admissible i w →
    ‖P (Q.accumulated Y i w)‖ ≤ w.length*ε →
    (∀ j, funded B B (Q.book (L j) i w)) →
    (∀ j, funded B B (Q.book (R j) i w)) →
    Q.everyStep R (inRegion D B') 0 i w → F B ε i w

theorem finite_test (hc : Convex ℝ D) (hg : Downward D) (hb : (fun _ => γ) ∈ D)
    (hu : ∀ g ∈ D, ∀ j, g j ≤ 1) (hk : Q.Bounds o Y R ℓ K)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hC : 0 < C) (hcb : C ≤ B') (hB : B' ≤ B) (hs : C*d+5*K ≤ (B'-C)*γ)
    (hs' : ∀ i w, Q.checks L C i w → ∀ x, holds B x →
      (∀ j, funded B (B-x j) (Q.book (L j) i w)) ∧ holds B (Q.balances L x i w))
    (hstart : ∀ x, 0 ≤ start x) (hw : witnesses Q o Y ht G update ℓ start D d)
    (hm : moves Q o (Q.correct o Y) ht G update pos H)
    (hb' : 0 ≤ b) (hz : ∀ x, ‖pos x‖ ≤ b) (hd : decomposes Q o Y H J P)
    (hf : sufficient Q Y L P R D F B B') :
    ∃ a b' : ℝ, 0 < a ∧ 0 ≤ b' ∧ ∀ ε : ℝ, 0 < ε →
      ∀ k n : ℕ, 0 < k → n ≤ k*horizon T C → k*horizon T C ≤ n+horizon T C →
      ∀ r : ℝ, a*r+b' ≤ n*ε → ∀ (i : S) (x : X),
      selected Q (Q.correct o Y) L ht G J update C r k (i,x) ≤ Q.probability n i (F B ε i) := by
  obtain ⟨a,e,ha,hb'',hcur⟩ :=
    projected_bound Q o Y L ht G update pos H J P hC hm hb' hz hd
  refine ⟨a,e,ha,hb'',?_⟩
  intro ε hε k n hp hn hn' r hr i x
  have heq : Q.probability n i (F B ε i) =
      Q.probability (k*horizon T C) i (fun w => F B ε i (w.take n)) := by
    have h := Q.expect_prefix n (k*horizon T C - n) i
      (fun w => if F B ε i w then (1:ℝ) else 0)
    rw [Nat.add_sub_of_le hn] at h
    exact h.symm
  rw [heq]
  refine dominates Q _ L ht G J update C r k (i,x) 0 _ ?_
  intro w h hmark
  rw [zero_add] at hmark
  have hl := h.length Q _ L G update C
  have hh := h.admissible Q _ L G update C
  have ha := ((Q.admissible_append i (w.take n) (w.drop n)).mp
    (by rw [List.take_append_drop]; exact hh)).1
  have hcrit := step_prefix Q R n (critical_steps Q o Y L ht G update R ℓ start hc hg hb
    hk he hC hcb hs hw h hp (Q.inherits_full o Y R ℓ hk hC.le (hstart x) i))
  have hnB := hC.le.trans hcb
  have hzB : holds B (0 : κ → ℝ) := fun _ => ⟨le_rfl,div_nonneg (hnB.trans hB) (by norm_num)⟩
  refine hf ε hε i _ ha ?_ ?_ ?_ hcrit
  · rw [List.length_take,hl,min_eq_left hn]
    exact (hcur k (i,x) w n r h (hl.trans_le hn') hmark).trans hr
  · simpa only [Pi.zero_apply,sub_zero] using
      paid_prefix Q L n (surplus_paid Q L G update hs' h hzB)
  · have hbnd : ∀ y, inRegion D B' y → ∀ j, y j ≤ B := by
      rintro y ⟨g,hg,h⟩ j
      rw [h j]
      exact (mul_le_of_le_one_right hnB (hu g hg j)).trans hB
    simpa only [Pi.zero_apply,sub_zero] using Q.everyStep_funded R hbnd le_rfl hcrit

end RenewableSelfRevision.Lower
