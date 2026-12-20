import RenewableSelfRevision.TraceWalk.Frame
import RenewableSelfRevision.TraceWalk.Resource
import RenewableSelfRevision.TraceWalk.Midpoint

/-! Any actual fixed-horizon guard between the inner and outer tests
has the same limit. The inspected deficit is the physical one at the cut. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology Reserve
open scoped Classical
variable {S A E ι κ : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Q : Law S A) (o s : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T B K : ℝ} {w : List A}
variable {G : Set (ι → ℝ)} {γ : ℝ} {x : ι → ℝ} {e : ℝ → ℝ}
  (hg : Joint.Geometry G γ) (he : ∀ j i a, Law.net (L j) i a = ℓ j (Y i a))
  (hx : 0 ≤ x) (t : Time T) (i : ι) {ε : ℝ}
  (ht : 0 < t.val) (hd : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
  {P : ℝ → List A → Prop} (hp : ∀ᶠ B in atTop, Frame Q s L G B (e B) x (P B))

def inspect (x : ι → ℝ) (ε B : ℝ) (w : List A) :=
  Q.balances L (B • x) s (w.take (ticks B t)) i / B < ε

include hg he hx ht hd hn hp

omit [FiniteDimensional ℝ E] in
theorem record_tested (hk : Q.Bounds o Y L ℓ K) :
    Tested Q s (Q.correct o Y) (ContinuousLinearMap.pi ℓ) t i
      (fun B w => P B w ∧ inspect Q s L t i x ε B w)
      (fun B => margin K (e B) B) id x G ε atTop := by
  filter_upwards [hp,hn,hd.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℝ)]
    with B hf hdB hd' hb
  intro w hw
  let z := recordPath Q o s Y ℓ B T w
  let d := margin K (e B) B
  change ((d,z) ∈ innerStrip G x t i ε → P B w ∧ inspect Q s L t i x ε B w) ∧
    (P B w ∧ inspect Q s L t i x ε B w → (d,z) ∈ outerStrip G x t i ε)
  have hc : |Q.balances L (B • x) s (w.take (ticks B t)) i - B * Wiener.reflectionAt x z t i|
      ≤ cushion K := book_record Q o s Y L ℓ hk he hb hx t i
  have hh : cushion K ≤ B*d := by
    unfold d margin
    rw [mul_add,mul_div_cancel₀ _ hb.ne']
    linarith only [hk.pos,mul_nonneg hb.le hdB]
  constructor
  · intro h
    refine ⟨book_inner Q o s Y L ℓ hg hk he hb hx hdB hd' hf (ht.le.trans t.property.2) hw h.1,?_⟩
    have hu : Wiener.reflectionAt x z t i + d < ε := h.2
    exact (div_lt_iff₀ hb).mpr (by
      linarith only [(abs_le.mp hc).2,hh,mul_lt_mul_of_pos_left hu hb])
  · rintro ⟨h,hh'⟩
    refine ⟨book_outer Q o s Y L ℓ hg hk he hb hx hdB hf h,?_⟩
    change Wiener.reflectionAt x z t i ≤ ε + d
    unfold inspect at hh'
    apply le_of_mul_le_mul_left _ hb
    linarith only [(abs_le.mp hc).1,hh,(div_lt_iff₀ hb).mp hh']

variable [MeasurableSpace E] [BorelSpace E]

theorem record_limit (hi : Room G x) (hε : 0 < ε) (h : Trace.Independent Q o Y ℓ)
    (hy : Q.center o (Q.row Y) = 0) :
    Tendsto (fun B => Q.probability (horizon T B) s (fun w => P B w ∧ inspect Q s L t i x ε B w))
      atTop (𝓝 ((Wiener.window (res Q o Y ℓ) T).real (strip G x t i ε))) := by
  obtain ⟨K,hk⟩ := Q.finite_channels o Y L ℓ
  exact sample_limit Q o s _ _ t i (Q.correct_centered o hy) h.1 (resource_diagonal Q o Y ℓ h)
    hg hx hi ht hε tendsto_id (margin_zero hd K)
    (record_tested Q o s Y L ℓ hg he hx t i ht hd hn hp hk)

include i in
theorem unmarked_limit (hi : Room G x) (h : Trace.Independent Q o Y ℓ)
    (hy : Q.center o (Q.row Y) = 0) :
    Tendsto (fun B => Q.probability (horizon T B) s (P B)) atTop
      (𝓝 (reach (res Q o Y ℓ) G T x)) := by
  have hh := record_limit Q o s Y L ℓ hg he hx t i ht hd hn hp hi
    (by norm_num : (0:ℝ) < 2) h hy
  rw [strip_whole t i hg] at hh
  apply hh.congr'
  filter_upwards [hp,hn,hd.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℝ)]
    with B hf hdB hd' hb
  unfold probability
  apply Q.expect_congr
  intro w _ _
  have hu (hw : P B w) : inspect Q s L t i x 2 B w := by
    obtain ⟨g,hg',hp'⟩ := hf.1 w hw (w.take (ticks B t)) (w.drop (ticks B t))
      (List.take_append_drop _ _).symm
    rw [inspect,hp' i,mul_right_comm,mul_div_cancel_right₀ _ hb.ne']
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (hg.cap g hg' i))
      (by linarith)
  split_ifs with h1 h2 h2
  · rfl
  · exact (h2 h1.1).elim
  · exact (h1 ⟨h2,hu h2⟩).elim
  · rfl



end RenewableSelfRevision.TraceWalk
