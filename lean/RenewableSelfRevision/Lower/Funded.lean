import RenewableSelfRevision.Lower.Support

/-! Initial stocks are full. All intermediate critical-channel states are
tested and every ordered receipt on a surplus channel is followed exactly.
Only the auxiliary offsets, never a physical line, can be initialized freely. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Finset Reserve
variable {S A κ ι X E : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : κ → S → A → List ℝ)
  {T : ℝ} (ht : 0 < T) {i : S} {C B K γ d : ℝ} {w : List A}
  (G : Set (X × C(Time T,E))) (update : X → C(Time T,E) → X)
  {k : ℕ} {s : S × X}

omit [Fintype S] in
theorem surplus_paid {M : S → A → E}
    (hs : ∀ i w, Q.checks L C i w → ∀ x, holds B x →
      (∀ j, funded B (B-x j) (Q.book (L j) i w)) ∧ holds B (Q.balances L x i w))
    (hr : Route Q M L G update C k s w)
    {x : κ → ℝ} (hx : holds B x) :
    ∀ j, funded B (B-x j) (Q.book (L j) s.1 w) := by
  induction hr generalizing x with
  | done =>
    intro j
    rw [book,funded]
    constructor <;> linarith only [hx j]
  | @join k s v w _ ha _ ih =>
    obtain ⟨hp,hh⟩ := hs _ _ ha.1 x hx
    intro j
    rw [book_append,paid_join,sub_sub_cancel]
    exact ⟨hp j,ih hh j⟩

omit [Fintype S] in
theorem paid_prefix {x : κ → ℝ} (n : ℕ)
    (hp : ∀ j, funded B (B-x j) (Q.book (L j) i w)) :
    ∀ j, funded B (B-x j) (Q.book (L j) i (w.take n)) := by
  intro j
  have hh := hp j
  rw [← List.take_append_drop n w,book_append,paid_join] at hh
  exact hh.1

omit [Fintype S] in
theorem step_prefix {x : κ → ℝ} {P : (κ → ℝ) → Prop} (n : ℕ)
    (hp : Q.everyStep L P x i w) : Q.everyStep L P x i (w.take n) := by
  constructor
  · intro a b e
    exact hp.1 a (b++w.drop n) (by rw [← List.append_assoc,← e,List.take_append_drop])
  · intro u a b e k
    exact hp.2 u a (b++w.drop n) (by rw [← List.cons_append,← List.append_assoc,← e,
      List.take_append_drop]) k

variable (R : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
    (start : X → ι → ℝ) {D : Set (ι → ℝ)}

def witnesses (D : Set (ι → ℝ)) (d : ℝ) :=
  ∀ x w, (x,w) ∈ G → w ⟨0,le_rfl,ht.le⟩ = 0 →
    (∀ t, w t ∈ support Q o (Q.correct o Y)) →
      ∃ y : Time T → ι → ℝ, envelope ℓ w (start x) y ∧
        (∀ t, WithinMargin D d (y t)) ∧ y (Wiener.lastTime ht.le) = start (update x w)

theorem critical_steps (hc : Convex ℝ D) (hg : Downward D) (hb : (fun _ => γ) ∈ D)
    (hk : Q.Bounds o Y R ℓ K) (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hC : 0 < C) (hcb : C ≤ B) (hs : C*d+5*K ≤ (B-C)*γ)
    (hw : witnesses Q o Y ht G update ℓ start D d)
    (hr : Route Q (Q.correct o Y) L G update C k s w)
    (hp : 0 < k) {x : ι → ℝ} (hx : Q.inherits o Y ℓ K C s.1 x (start s.2)) :
    Q.everyStep R (inRegion D B) x s.1 w := by
  induction hr generalizing x with
  | done => exact False.elim (Nat.lt_irrefl _ hp)
  | @join k s v w hv ha hr ih =>
    obtain ⟨y,hy,hm,hu⟩ := hw _ _ ha.2 (Q.scaledPath_zero _ _ ht.le C v.val)
      (path_support Q o _ hv C)
    obtain ⟨hh,hj⟩ := Q.inner_block o Y R ℓ hc hg hb hk he hC hcb hs ht.le
      ((mem_histories ..).mp v.property) hx hy hm
    rcases Nat.eq_zero_or_pos k with h|h
    · have hnil := hr.length Q _ L G update C
      rw [h,zero_mul,List.length_eq_zero_iff] at hnil
      rwa [hnil,List.append_nil]
    · rw [Wiener.lastTime] at hu
      rw [hu] at hj
      exact Q.everyStep_join R hh (ih h hj)

end RenewableSelfRevision.Lower
