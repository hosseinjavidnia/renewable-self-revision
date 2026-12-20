import RenewableSelfRevision.TraceWalk.Companions

/-! The reference experiment uses actual ordered payments, prepared
critical deficits and fully funded companion stores. The marked path is
sampled under the unconditioned reference transition law. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open Markov Markov.Law MeasureTheory Coefficient Filter Topology Reserve
open scoped Classical
variable {S A E ι κ : Type*} [Fintype S] [Fintype A] [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (Q : Law S A) (o s : S) (Y : S → A → E)
  (L : ι → S → A → List ℝ) (ℓ : ι → E →L[ℝ] ℝ)
  {T B K : ℝ} {w : List A}
variable [MeasurableSpace E] [BorelSpace E]
  (R : κ → S → A → List ℝ)
  {G : Set (ι → ℝ)} {γ ε : ℝ} {e : ℝ → ℝ} {P : ℝ → (ι → ℝ) → List A → Prop}
  (hg : Joint.Geometry G γ) (he : ∀ j i a, Law.net (L j) i a = ℓ j (Y i a))
  (ht : 0 < T) (i : ι) (hε : 0 < ε)
  (h : Trace.Independent Q o Y ℓ) (hy : Q.center o (Q.row Y) = 0)
  (hR : ∀ j, Q.center o (Q.row (Law.net (R j))) < 0)
  (hd : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
  (hp : Prepared Q s L G P e)

def numerator (G : Set (ι → ℝ)) (ht : 0 < T) (i : ι) (ε B : ℝ)
    (P : (ι → ℝ) → List A → Prop) :=
  total Q s R G (T+T) B (fun x w => P x w ∧ inspect Q s L (mid ht) i x ε B w)

def experiment (G : Set (ι → ℝ)) (ht : 0 < T) (i : ι) (ε B : ℝ)
    (P : (ι → ℝ) → List A → Prop) :=
  numerator Q s L R G ht i ε B P / total Q s R G (T+T) B P

include hg he ht i h hy hR hd hn hp

theorem prepared_mass :
    Tendsto (fun B => total Q s R G (T+T) B (P B)) atTop
      (𝓝 (∫ x in G, reach (res Q o Y ℓ) G (T+T) x)) := by
  apply total_limit Q o s R hR (add_pos ht ht) hg.compact hp.1
  filter_upwards [room_ae hg,ae_restrict_mem hg.compact.isClosed.measurableSet] with x hx hx'
  exact unmarked_limit Q o s Y L ℓ hg he hx.1 (mid ht) i ht hd hn
    (P:=fun B => P B x) (hp.2.mono fun _ h => h x hx') hx.2 h hy

theorem prepared_positive :
    ∀ᶠ B in atTop, 0 < total Q s R G (T+T) B (P B) :=
  (prepared_mass Q o s Y L ℓ R hg he ht i h hy hR hd hn hp).eventually_const_lt
    (reach_integral_pos _ hg)

include hε

theorem prepared_strip :
    Tendsto (fun B => numerator Q s L R G ht i ε B (P B)) atTop
      (𝓝 (∫ x in G, glance (res Q o Y ℓ) G ht i ε x)) := by
  apply total_limit Q o s R hR (add_pos ht ht) hg.compact
    (P:=fun B x w => P B x w ∧ inspect Q s L (mid ht) i x ε B w)
  · filter_upwards [hp.1] with B hB
    exact fun w => (hB w).inter (inspect_measurable Q s L (mid ht) i ε w)
  · filter_upwards [room_ae hg,ae_restrict_mem hg.compact.isClosed.measurableSet] with x hx hx'
    exact record_limit Q o s Y L ℓ hg he hx.1 (mid ht) i ht hd hn
      (P:=fun B => P B x) (hp.2.mono fun _ h => h x hx') hx.2 hε h hy

theorem reference_limit :
    Tendsto (fun B => experiment Q s L R G ht i ε B (P B)) atTop
      (𝓝 (observed (res Q o Y ℓ) G ht i ε)) := by
  rw [observed_integral _ hg ht i]
  exact (prepared_strip Q o s Y L ℓ R hg he ht i hε h hy hR hd hn hp).div
    (prepared_mass Q o s Y L ℓ R hg he ht i h hy hR hd hn hp) (reach_integral_pos _ hg).ne'

omit hd hn hp in
theorem exact_reference :
    Tendsto (fun B => experiment Q s L R G ht i ε B (exactGuard Q s L G B)) atTop
      (𝓝 (ratio (res Q o Y ℓ) G T i ε)) := by
  rw [← observed_eq _ _ hg h.1 (resource_diagonal Q o Y ℓ h) ht i hε]
  exact reference_limit Q o s Y L ℓ R hg he ht i hε h hy hR
    tendsto_const_nhds (Eventually.of_forall fun _ => le_rfl) (exact_prepared Q s L hg)




end RenewableSelfRevision.TraceWalk
