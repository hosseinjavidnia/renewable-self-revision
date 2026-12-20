import RenewableSelfRevision.TraceWalk.Booked

/-! Inner and outer physical observations at the ordered payment level.
The initial vector is prepared at B times the specified deficit. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology Reserve
open scoped Classical
variable {S A E ι κ : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Q : Law S A) (o s : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T B K : ℝ} {w : List A}
variable {G : Set (ι → ℝ)} {γ d : ℝ} {x : ι → ℝ} {P : List A → Prop}
  (hg : Joint.Geometry G γ) (hk : Q.Bounds o Y L ℓ K)
  (he : ∀ j i a, Law.net (L j) i a = ℓ j (Y i a)) (hb : 0 < B) (hx : 0 ≤ x)

def Frame (G : Set (ι → ℝ)) (B d : ℝ) (x : ι → ℝ) (P : List A → Prop) : Prop :=
  (∀ w, P w → Q.endpoints L (inRegion G ((1+d)*B)) (B • x) s w) ∧
  ∀ w, Q.everyStep L (inRegion G ((1-d)*B)) (B • x) s w → P w

def margin (K d B : ℝ) := d + (cushion K + 2*K)/B

theorem margin_zero {e : ℝ → ℝ} (hd : Tendsto e atTop (𝓝 0)) (K : ℝ) :
    Tendsto (fun B => margin K (e B) B) atTop (𝓝 0) := by
  simpa only [add_zero] using hd.add
    (tendsto_const_nhds.div_atTop (a:=cushion K + 2*K) tendsto_id)

include hg hb in
omit [Fintype ι] in
theorem inner_state (hd : 0 ≤ d) (hd' : d < 1)
    {y z : ι → ℝ} (hy : 0 ≤ y) {r : ℝ} (hr : margin K d B < r)
    (hz : (fun i => z i + r) ∈ G)
    (h : ∀ i, y i ≤ B * z i + cushion K + 2*K) :
    inRegion G ((1-d)*B) y := by
  have hc : 0 < (1-d)*B := mul_pos (sub_pos.mpr hd') hb
  refine ⟨fun i => y i / ((1-d)*B),hg.down _ hz _
    (fun i => div_nonneg (hy i) hc.le) (fun i => ?_), fun i => (mul_div_cancel₀ _ hc.ne').symm⟩
  apply (div_le_iff₀ hc).mpr
  rw [margin,← lt_sub_iff_add_lt',div_lt_iff₀ hb] at hr
  have hh := mul_le_mul_of_nonneg_left (hg.cap _ hz i) (mul_nonneg hd hb.le)
  change y i ≤ (z i+r)*((1-d)*B)
  linarith only [hh,hr,h i]

include hg hb he hk hx

omit [FiniteDimensional ℝ E] in
theorem book_outer (hd : 0 ≤ d) (hf : Frame Q s L G B d x P) (hw : P w) :
    (margin K d B,recordPath Q o s Y ℓ B T w) ∈ outside G x T := by
  have hh := hk.pos
  have hm := cushion_nn hh.le
  intro t
  apply Upper.infDist_of_margin hg.down hg.nn (show 0 ≤ margin K d B by unfold margin; positivity)
    (reflection_nn x T _ _)
  have he' := hf.1 w hw (w.take (ticks B t)) (w.drop (ticks B t)) (List.take_append_drop _ _).symm
  obtain ⟨g,hg',hp⟩ := outer_projection hb hd hg.cap he'
  refine ⟨g,hg',fun i => ?_⟩
  have hu := (abs_le.mp (book_record Q o s Y L ℓ (w:=w) hk he hb hx t i)).1
  have ht := (div_le_iff₀ hb).mp (hp i)
  change Wiener.reflectionAt x (recordPath Q o s Y ℓ B T w) t i ≤ g i + margin K d B
  rw [margin,← add_assoc,← sub_le_iff_le_add',le_div_iff₀ hb]
  linarith only [ht,hu,hh]

omit [FiniteDimensional ℝ E] in
theorem book_inner (hd : 0 ≤ d) (hd' : d < 1) (hf : Frame Q s L G B d x P)
    (ht : 0 ≤ T) (hw : w.length = horizon T B)
    (h : (margin K d B,recordPath Q o s Y ℓ B T w) ∈ inside G x T) : P w := by
  obtain ⟨r,_,hr,h⟩ := h
  let z := Wiener.reflectionAt x (recordPath Q o s Y ℓ B T w)
  have cut (u b : List A) (e : w = u ++ b) :
      ∃ t : Time T, ∀ i, Q.balances L (B • x) s u i ≤ B * z t i + cushion K := by
    have hu : u.length ≤ w.length := by simp [e]
    have hn : (w.length:ℝ) ≤ B^2*T := by rw [hw]; exact Nat.floor_le (by positivity)
    obtain ⟨t,htt⟩ := at_cut (t:=(⟨T,ht,le_rfl⟩ : Time T)) hb hu hn
    have heq : w.take (ticks B t.val) = u := by rw [ticks,htt,Nat.floor_natCast,e,List.take_left]
    refine ⟨t.val,fun i => ?_⟩
    have hh := (abs_le.mp (book_record Q o s Y L ℓ (w:=w) hk he hb hx t.val i)).2
    rw [heq] at hh
    exact (sub_le_iff_le_add'.mp hh)
  have hn : 0 ≤ B • x := fun i => mul_nonneg hb.le (hx i)
  apply hf.2
  constructor
  · intro u b e
    obtain ⟨t,hc⟩ := cut u b e
    exact inner_state hg hb hd hd' (Q.balances_nn L hn s u) hr (z:=z t) (h t)
      (fun i => (hc i).trans (le_add_of_nonneg_right (by have := hk.pos; positivity)))
  · intro u a b e k
    obtain ⟨t,hc⟩ := cut u (a::b) e
    apply inner_state hg hb hd hd' (fun j => end_nonneg (Q.balances_nn L hn s u j) _)
      hr (z:=z t) (h t)
    exact fun j => (step_record Q o Y L ℓ hk j _ a (Q.balances_nn L hn s u) k).trans
      (add_le_add_right (hc j) _)

end RenewableSelfRevision.TraceWalk
