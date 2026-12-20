import RenewableSelfRevision.TraceWalk.Sample
import RenewableSelfRevision.Markov.Companions

/-! The physical list process at a prepared deficit, before imposing
a survival test. Errors are uniform over all words and all times. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology Reserve
open scoped Classical
variable {S A E ι κ : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Q : Law S A) (o s : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T B K : ℝ} {w : List A}

omit [Fintype S] in
theorem book_control (P : S → A → List ℝ) {v : Time T → ℝ} {x C : ℝ}
    (hb : 0 < B) (hx : 0 ≤ x) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hP : boundedLists P K) (hv : Q.tracks (Law.net P) s w B C v)
    (t : Time T) (hu : BddBelow (Set.range fun r : Set.Iic t => v r.val)) :
    let R := reflected x (v t) (Set.range fun r : Set.Iic t => v r.val)
    |run (B*x) (Q.book P s (w.take (ticks B t))) - B*R| ≤ 2*C+K := by
  intro R
  let k := ticks B t
  have hn := mul_nonneg hb.le hx
  have hw := abs_le.mp (hv t)
  have he : (Q.book P s (w.take k)).sum = Q.partialSum (Law.net P) s w k := Q.book_sum P s _
  rw [abs_le]
  constructor
  · let r := run (B*x) (Q.book P s (w.take k))
    have hr : R ≤ (r + (2*C+K))/B := by
      apply (reflected_le_iff hu).mpr
      constructor
      · rw [le_div_iff₀ hb]
        have hl := ((run_le hn _ _).mp (le_refl r)).1
        rw [he] at hl
        unfold k at hl
        linarith only [hw.2,hl,hC,hK]
      · rintro _ ⟨u,rfl⟩
        rw [le_div_iff₀ hb]
        have h := Q.boundary_lower P hn s (w.take k) (ticks B u.val)
        have hl := ticks_mono B (show u.val ≤ t from u.property)
        rw [partialSum,List.take_take,min_eq_left hl] at h
        have hs := abs_le.mp (hv u.val)
        unfold partialSum at hs hw
        change (v t - v u.val) * B ≤ r + (2*C+K)
        unfold r k
        linarith only [h,hw.2,hs.1,hK]
    have hh := (le_div_iff₀ hb).mp hr
    change -(2*C+K) ≤ r - B*R
    linarith only [hh]
  · rw [sub_le_iff_le_add,run_le hn]
    obtain ⟨h,h'⟩ := reflected_bounds hu x (v t)
    change x+v t ≤ R at h
    constructor
    · rw [he]
      linarith only [mul_le_mul_of_nonneg_left h hb.le,hw.1,hC,hK]
    · intro a b hab
      let m := Q.completed P s (w.take k) a.length
      have hm : m ≤ k := (Q.completed_le P s (w.take k) _).trans (List.length_take_le _ _)
      obtain ⟨u,hu'⟩ := at_cut (t:=t) hb hm (Nat.floor_le (mul_nonneg (sq_nonneg _) t.property.1))
      have hc : ticks B u.val = m := by rw [ticks,hu',Nat.floor_natCast]
      have hp := (abs_le.mp (Q.prefix_error P hK hP s (w.take k) a.length)).1
      change -K ≤ ((Q.book P s (w.take k)).take a.length).sum -
        Q.partialSum (Law.net P) s (w.take k) m at hp
      rw [hab,List.take_left,partialSum,List.take_take,min_eq_left hm] at hp
      rw [hab,List.sum_append] at he
      have hs := (abs_le.mp (hv u.val)).2
      rw [hc,partialSum] at hs
      have hh := h' _ (Set.mem_range_self u)
      change v t - v u.val ≤ R at hh
      linarith only [mul_le_mul_of_nonneg_left hh hb.le,hs,hw.1,hp,he]

def recordPath (B T : ℝ) (w : List A) :=
  Wiener.project (ContinuousLinearMap.pi ℓ) T (Q.scaledPath (Q.correct o Y) s T B w)

def cushion (K : ℝ) := 2*(K*K+2*K) + K

theorem cushion_nn (hk : 0 ≤ K) : 0 ≤ cushion K := by unfold cushion; positivity

omit [FiniteDimensional ℝ E] in
theorem book_record (hk : Q.Bounds o Y L ℓ K)
    (he : ∀ j i a, Law.net (L j) i a = ℓ j (Y i a)) (hb : 0 < B)
    {x : ι → ℝ} (hx : 0 ≤ x) (t : Time T) (j : ι) :
    |Q.balances L (B • x) s (w.take (ticks B t)) j -
      B * Wiener.reflectionAt x (recordPath Q o s Y ℓ B T w) t j| ≤ cushion K :=
  book_control Q s (L j) hb (hx j) hk.pos.le
    (by have := hk.pos; positivity) (hk.paid j) (Q.tracks_all o Y L ℓ hk hb he s w T j) t
    (Wiener.prefix_bounded (recordPath Q o s Y ℓ B T w) t j)

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem step_record (hk : Q.Bounds o Y L ℓ K) (j : ι) (i : S) (a : A)
    {x : ι → ℝ} (hx : 0 ≤ x) (k : ι → ℕ) :
    Law.inside L x i a k j ≤ x j + 2*K := by
  have hh : covered (x j) (fun _ : S => 0) i K 0 (x j-K) :=
    ⟨hx j,by simp⟩
  have hu := covered_inside (L j) hh (fun _ => by simp) (hk.paid j) a (k j)
  exact hu.trans_eq (by ring)



end RenewableSelfRevision.TraceWalk
