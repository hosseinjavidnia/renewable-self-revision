import RenewableSelfRevision.Markov.Outer

/-! A block with a returning witness preserves a single invariant, including
the *unmodified* physical endpoint, even for arbitrarily many repetitions. -/
noncomputable section
namespace RenewableSelfRevision.Markov.Law
open RenewableSelfRevision.Reserve RenewableSelfRevision.Coefficient
variable {S A κ E : Type*} [Fintype S] [Fintype A] [Fintype κ] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q : Law S A) (o : S) (Y : S → A → E)
    (L : κ → S → A → List ℝ) (ℓ : κ → E →L[ℝ] ℝ)
    {G : Set (κ → ℝ)} {B T K C d γ : ℝ} {x y z : κ → ℝ} {i : S} {w : List A}

omit [Fintype κ] in
theorem inner_projection (hc : Convex ℝ G) (hg : Downward G) (hb : (fun _ => γ) ∈ G)
    (hC : 0 < C) (hcb : C ≤ B) (hs : C*d+5*K ≤ (B-C)*γ)
    (hx : 0 ≤ x) (hy : WithinMargin G d y) (hu : ∀ j, x j ≤ C*y j + 5*K) :
    inRegion G B x := by
  have hp := hC.trans_le hcb
  have h : WithinMargin G (d+5*K/C) (fun j => x j / C) := by
    refine hy.of_le_add (fun j => ?_)
    change x j / C ≤ y j + 5*K/C
    rw [div_le_iff₀ hC,add_mul,div_mul_cancel₀ _ hC.ne']
    linarith only [hu j]
  have hs' : C*(d+5*K/C) ≤ (B-C)*γ := by
    rwa [mul_add,mul_div_cancel₀ _ hC.ne']
  refine ⟨_,h.at_capacity (fun j => div_nonneg (hx j) hC.le) hc hg hb hp hC.le hcb hs',?_⟩
  intro j
  change x j = B*(C/B*(x j/C))
  field_simp

def inherits (K C : ℝ) (i : S) (x z : κ → ℝ) :=
  ∀ j, covered (x j) (Q.potential o Y (ℓ j)) i K K (C*z j)

omit [Fintype κ] in
theorem inherits_full (hk : Q.Bounds o Y L ℓ K) (hC : 0 ≤ C) (hz : 0 ≤ z) (i : S) :
    Q.inherits o Y ℓ K C i 0 z := by
  intro j
  refine ⟨le_rfl,?_⟩
  change 0 + _ ≤ _
  linarith only [(abs_le.mp (hk.pot j i)).2,mul_nonneg hC (hz j),hk.pos]

def envelope (w : C(Time T,E)) (z : κ → ℝ) (y : Time T → κ → ℝ) :=
  ∀ t j, reflected (z j) (ℓ j (w t)) (Set.range (fun s : Set.Iic t => ℓ j (w s.val))) ≤ y t j

omit [Fintype κ] in
theorem inherits_cut (hk : Q.Bounds o Y L ℓ K)
    (he : ∀ j i a, net (L j) i a = ℓ j (Y i a)) (hC : 0 < C)
    (hx : Q.inherits o Y ℓ K C i x z)
    {t : Time T} {m : ℕ} (ht : checkpoint C w.length m t) (hm : m ≤ w.length)
    {f : Time T → κ → ℝ} (hf : envelope ℓ (Q.scaledPath (Q.correct o Y) i T C w) z f) :
    Q.inherits o Y ℓ K C (Q.last i (w.take m)) (Q.balances L x i (w.take m)) (f t) :=
  fun j => Q.at_checkpoint_covered o Y (L j) (ℓ j) (he j) hk.pos.le (hk.paid j) (hk.pot j)
    hC (hx j) ht hm (hf t j)

omit [Fintype κ] in
theorem inner_block (hc : Convex ℝ G) (hg : Downward G) (hb : (fun _ => γ) ∈ G)
    (hk : Q.Bounds o Y L ℓ K) (he : ∀ j i a, net (L j) i a = ℓ j (Y i a))
    (hC : 0 < C) (hcb : C ≤ B) (hs : C*d+5*K ≤ (B-C)*γ)
    (ht : 0 ≤ T) (hw : w.length = horizon T C)
    (hx : Q.inherits o Y ℓ K C i x z)
    {f : Time T → κ → ℝ} (hf : envelope ℓ (Q.scaledPath (Q.correct o Y) i T C w) z f)
    (hm : ∀ t, WithinMargin G d (f t)) :
    Q.everyStep L (inRegion G B) x i w ∧
    Q.inherits o Y ℓ K C (Q.last i w) (Q.balances L x i w) (f ⟨T,ht,le_rfl⟩) := by
  have cut (u v : List A) (e : w = u ++ v) :
      ∃ t, Q.inherits o Y ℓ K C (Q.last i u) (Q.balances L x i u) (f t) := by
    have hu : u.length ≤ w.length := by simp [e]
    obtain ⟨t,htt⟩ := at_prefix ht hC hw hu
    have h := Q.inherits_cut o Y L ℓ hk he hC hx htt hu hf
    have heq : w.take u.length = u := by rw [e,List.take_left]
    rw [heq] at h
    exact ⟨t,h⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u v e
    obtain ⟨t,h⟩ := cut u v e
    refine inner_projection hc hg hb hC hcb hs (fun j => (h j).1) (hm t) (fun j => ?_)
    linarith only [(h j).2,(abs_le.mp (hk.pot j (Q.last i u))).1,hk.pos]
  · intro u a v e k
    obtain ⟨t,h⟩ := cut u (a::v) e
    refine inner_projection hc hg hb hC hcb hs (fun j => end_nonneg (h j).1 _)
      (hm t) (fun j => ?_)
    exact (covered_inside (L j) (h j) (hk.pot j) (hk.paid j) a (k j)).trans_eq (by ring)
  · have hh : checkpoint C w.length w.length (⟨T,ht,le_rfl⟩ : Time T) := by
      refine Or.inr ⟨rfl,?_⟩
      rw [hw]
      exact Nat.floor_le (mul_nonneg (sq_nonneg _) ht)
    simpa only [List.take_length] using Q.inherits_cut o Y L ℓ hk he hC hx hh le_rfl hf

end RenewableSelfRevision.Markov.Law
