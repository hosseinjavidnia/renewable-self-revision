import RenewableSelfRevision.Order.Iteration
import RenewableSelfRevision.Lower.Test

/-!
# Physical implications of a bounded cumulative corrected vector

The corrector is charged only at two endpoints. The argument allows arbitrary
finite ordered transfer lists with different lengths on different channels.
-/

noncomputable section
namespace RenewableSelfRevision.Order
open Markov Markov.Law MeasureTheory Filter Set Topology Reserve
open scoped Classical

variable {S A E κ ι : Type*} [Fintype A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Law S A) (L : κ → S → A → List ℝ)
    (R : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
    {c p C B K d γ D : ℝ} {i : S} {w : List A}

def box (ι : Type*) (γ : ℝ) : Set (ι → ℝ) :=
  {x | ∀ j, 0 ≤ x j ∧ x j ≤ γ}

theorem scalar_inner {u : List ℝ} (hd : 0 ≤ d)
    (h : ∀ k, |(u.take k).sum| ≤ d) : safe (2*d) 0 u := by
  intro v t ht
  have hv := h v.length
  rw [ht, List.take_left] at hv
  rw [run_le le_rfl]
  refine ⟨by linarith [(abs_le.mp hv).2], ?_⟩
  intro a b hab
  have ha := h a.length
  rw [ht, hab, List.append_assoc, List.take_left] at ha
  rw [hab,List.sum_append] at hv
  linarith [(abs_le.mp ha).1, (abs_le.mp hv).2]

theorem inner_everyStep (hB : 0 < B) (hd : d ≤ B*γ)
    (h : ∀ j, safe d 0 (Q.book (R j) i w)) :
    Q.everyStep R (inRegion (box ι γ) B) 0 i w := by
  have hh (x : ι → ℝ)
      (hx : ∀ j, ∃ u v, Q.book (R j) i w = u ++ v ∧ x j = run 0 u) :
      inRegion (box ι γ) B x := by
    refine ⟨fun j => x j / B,fun j => ?_,fun j => (mul_div_cancel₀ _ hB.ne').symm⟩
    obtain ⟨u,v,he,hx'⟩ := hx j
    dsimp only
    rw [hx']
    exact ⟨div_nonneg (end_nonneg le_rfl u) hB.le,
      (div_le_iff₀' hB).mpr ((h j u v he).trans hd)⟩
  constructor
  · intro a b he
    apply hh
    intro j
    rw [he, book_append]
    exact ⟨_,_,rfl,rfl⟩
  · intro u a v he k
    apply hh
    intro j
    rw [he,book_append,book]
    let t := R j (Q.last i u) a
    refine ⟨Q.book (R j) i u ++ t.take (k j),
      t.drop (k j) ++ Q.book (R j) (Q.dest (Q.last i u) a) v,?_,?_⟩
    · rw [List.append_assoc,← List.append_assoc (t.take _),List.take_append_drop]
    · rw [joined]
      rfl

theorem inner_funded (hd : d ≤ B)
    (h : ∀ j, safe d 0 (Q.book (R j) i w)) :
    ∀ j, funded B B (Q.book (R j) i w) := by
  intro j
  have hh : safe B 0 (Q.book (R j) i w) := fun u v he => (h j u v he).trans hd
  simpa only [sub_zero] using (funded_iff (B := B) le_rfl _).mpr hh

variable [Fintype S] (o : S) (Y : S → A → E)

theorem corrector_error (hk : Q.Bounds o Y R ℓ K) (j : ι) (i : S) (w : List A) :
    |ℓ j (Q.accumulated (Q.correct o Y) i w) - ℓ j (Q.accumulated Y i w)| ≤ 2*K := by
  rw [telescope, map_sub, map_add]
  have h := hk.pot j (Q.last i w)
  have h' := hk.pot j i
  unfold potential at h h'
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h,abs_le.mp h']

theorem inner_book (hk : Q.Bounds o Y R ℓ K)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (h : ∀ k, ‖Q.partialSum (Q.correct o Y) i w k‖ ≤ d)
    (j : ι) (k : ℕ) :
    |((Q.book (R j) i w).take k).sum| ≤ K*d + 3*K := by
  let t := Q.completed (R j) i w k
  have hp := Q.prefix_error (R j) hk.pos.le (hk.paid j) i w k
  change |_ - Q.accumulated (net (R j)) i (w.take t)| ≤ K at hp
  rw [Q.read_total Y (ℓ j) (he j)] at hp
  have hc := corrector_error Q R ℓ o Y hk j i (w.take t)
  have hh := ((ℓ j).le_opNorm _).trans
    (mul_le_mul (hk.read j) (h t) (norm_nonneg _) hk.pos.le)
  rw [partialSum,Real.norm_eq_abs] at hh
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hp,abs_le.mp hc,abs_le.mp hh]

theorem retained_physical (hk : Q.Bounds o Y R ℓ K)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hg : γ ≤ 1)
    (hfit : 2*(K*((1+c)*C) + 3*K) ≤ B*γ)
    (h : retained Q L (Q.correct o Y) B C c i 0 0 w) :
    (∀ j, funded B B (Q.book (L j) i w)) ∧ (∀ j, funded B B (Q.book (R j) i w)) ∧
      Q.everyStep R (inRegion (box ι γ) B) 0 i w := by
  have h0 (k : ℕ) : ‖Q.partialSum (Q.correct o Y) i w k‖ ≤ (1+c)*C := by
    simpa using h.1 k
  have hK := hk.pos
  have hs := fun j => scalar_inner (by positivity) (inner_book Q R ℓ o Y hk he h0 j)
  exact ⟨fun j => by simpa using h.2 j,
    inner_funded Q R (hfit.trans (mul_le_of_le_one_right hB.le hg)) hs,
    inner_everyStep Q R hB hfit hs⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : E →L[ℝ] V) {F : ℝ → ℝ → S → List A → Prop}

theorem retained_current (B C c : ℝ) :
    ∃ b : ℝ, ∀ i w, retained Q L (Q.correct o Y) B C c i 0 0 w →
      ‖P (Q.accumulated Y i w)‖ ≤ b := by
  obtain ⟨U,_,hu⟩ := finite_bound (fun i => ‖Q.corrector o (Q.row Y) i‖)
  refine ⟨‖P‖ * ((1+c)*C + 2*U),fun i w hw => ?_⟩
  have hh : ‖Q.accumulated (Q.correct o Y) i w‖ ≤ (1+c)*C := by
    simpa [partialSum] using hw.1 w.length
  have hh₁ : ∀ j, ‖Q.corrector o (Q.row Y) j‖ ≤ U := fun j => (le_abs_self _).trans (hu j)
  refine (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have he : Q.accumulated Y i w =
      Q.accumulated (Q.correct o Y) i w + Q.corrector o (Q.row Y) i -
        Q.corrector o (Q.row Y) (Q.last i w) := by rw [telescope]; abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add hh (hh₁ i))) (hh₁ _)).trans_eq (by ring))

theorem retained_to_test (hk : Q.Bounds o Y R ℓ K)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hB : 0 < B) (hC : 0 < C) (hc : 0 < c) (hg : γ ≤ 1)
    (hfit : 2*(K*((1+c)*C) + 3*K) ≤ B*γ)
    (hf : Lower.sufficient Q Y L P R (box ι γ) F B B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i,
      Q.probability n i (retained Q L (Q.correct o Y) B C c i 0 0) ≤
        Q.probability n i (F B ε i) := by
  obtain ⟨b,hb⟩ := retained_current Q L o Y P B C c
  have hn := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hε
  filter_upwards [hn.eventually (eventually_ge_atTop b)] with n hn'
  intro i
  refine prob_supported Q (fun w hw ha hh => ?_)
  obtain ⟨hl,hr,ht⟩ := retained_physical Q L R ℓ o Y hk he hB hC hc hg hfit hh
  exact hf ε hε i w ha ((hb i w hh).trans (by rw [hw]; exact hn')) hl hr ht

end RenewableSelfRevision.Order
