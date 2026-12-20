import RenewableSelfRevision.Lower.Offset
import RenewableSelfRevision.Coefficient.Equality

noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Coefficient Filter Topology Real
open scoped Classical InnerProductSpace

theorem choose_scale {r rate γ : ℝ} (hγ : 0 < γ) (hr : r < rate) :
    ∃ a : ℝ, 0 < a ∧ r/a^2 < rate ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 8*δ < (a-1)*γ := by
  have hc : ContinuousAt (fun a : ℝ => r/a^2) 1 :=
    continuousAt_const.div (continuousAt_id.pow 2) (by norm_num)
  have he : ∀ᶠ a : ℝ in 𝓝[>] 1, r/a^2 < rate :=
    eventually_nhdsWithin_of_eventually_nhds
      (hc.tendsto.eventually_lt_const (by simpa using hr))
  obtain ⟨a,ha,ha'⟩ := (he.and self_mem_nhdsWithin).exists
  have hp : 1 < a := ha'
  have hg := mul_pos (sub_pos.mpr hp) hγ
  obtain ⟨δ,hd,h⟩ := exists_between (lt_min zero_lt_one
    (div_pos hg (show (0:ℝ) < 8 by norm_num)))
  rw [lt_min_iff] at h
  exact ⟨a,zero_lt_one.trans hp,ha,δ,hd,h.1.le,(lt_div_iff₀' (by norm_num : (0:ℝ) < 8)).mp h.2⟩

theorem choose_duration {r rate c : ℝ} (hr : r < rate) (hc : 0 < c) :
    ∃ T : ℝ, 0 < T ∧ (T+1)*r < log (c * exp (rate*T)/2) := by
  obtain ⟨T,ht,h⟩ := ((tendsto_id.atTop_mul_const (sub_pos.mpr hr)).eventually
    (eventually_gt_atTop (r-log c+log 2)) |>.and (eventually_gt_atTop 0)).exists
  refine ⟨T,h,?_⟩
  rw [log_div (by positivity) (by norm_num),log_mul hc.ne' (exp_pos _).ne',log_exp]
  change r-log c+log 2 < T*(rate-r) at ht
  linarith

variable {S A κ I F E V : Type*} [Fintype S] [Fintype A] [Fintype I] [Fintype F] [Fintype κ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E)
  (L : κ → S → A → List ℝ)
  (R : I ⊕ F → S → A → List ℝ)
  (ℓ : I ⊕ F → E →L[ℝ] ℝ) (P : E →L[ℝ] V)
  {D : Set (I ⊕ F → ℝ)} {γ D₀ K₀ r base : ℝ}
  {F₀ : ℝ → ℝ → S → List A → Prop} {p : S → List A → ℝ} {e : ℝ → ℝ}

def returns (D : Set (I ⊕ F → ℝ)) (δ : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, ∀ hT : 0 < T, ∃ x ∈ startDomain D, ∀ u z,
    c * exp (jointRate ℓ (lawMap Q o Y) P D*T) * exp (‖z‖/2) ≤
      tubeWeight Q o (Q.correct o Y) (show 0 < T+1 by linarith)
        (openSet Q o Y ℓ D (show 0 < T+1 by linarith) x δ) (reduced Q o Y ℓ P) u z

theorem conclude
    (hy : Q.center o (Q.row Y) = 0)
    (hL : ∀ j, Q.center o (Q.row (net (L j))) < 0)
    (he : ∀ j i a, net (R j) i a = ℓ j (Y i a))
    (hc : Convex ℝ D) (hg : Downward D) (hb : (fun _ => γ) ∈ D)
    (hu : ∀ g ∈ D, ∀ j, g j ≤ 1) (hnn : ∀ g ∈ D, 0 ≤ g) (hγ : 0 < γ)
    (htest : ∀ᶠ B in atTop, sufficient Q Y L P R D F₀ B ((1-e B)*B))
    (he' : Tendsto e atTop (𝓝 0)) (hn : ∀ᶠ B in atTop, 0 ≤ e B)
    (hp : normalization Q p F₀ base D₀ K₀)
    (hret : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → returns Q o Y ℓ P D δ)
    (hr : r < jointRate ℓ (lawMap Q o Y) P D) :
    Upper.OrderedLower p F₀ base r := by
  obtain ⟨a,ha,hq,δ,hd,hd',hs⟩ := choose_scale hγ hr
  obtain ⟨c,hc',h⟩ := hret δ hd hd'
  obtain ⟨T,hT,hcost⟩ := choose_duration hq hc'
  obtain ⟨x,hx,hw⟩ := h T hT
  have hx' : 0 ≤ x := fun i => hnn (Sum.elim x (fun _ => 0)) hx (.inl i)
  have ht : 0 < T+1 := by linarith
  letI : Nonempty (Join.Offset (Join.offsets ℓ (lawMap Q o Y)) F δ) := ⟨Join.origin hd.le⟩
  exact fixed_window Q o Y L ht (openSet Q o Y ℓ D ht x δ) (Join.update ℓ ht.le)
    Join.pos (Join.forced ℓ) (reduced Q o Y ℓ P) P R ℓ (Join.start x)
    hy hL he hc hg hb hu hγ (Join.start_nn x hx' hd.le)
    (certificate Q o Y ℓ D ht x hd.le) (movement Q o Y ℓ D ht x hd.le)
    hd.le (fun u => (pi_norm_le_iff_of_nonneg hd.le).mpr
      (fun i => (Real.norm_eq_abs _).trans_le (Join.pos_bounds u i)))
    (decomposition Q o Y ℓ P) htest he' hn hp (Join.event_open ..)
    (mul_pos hc' (exp_pos _)) hw ha (by positivity) hs hcost

end RenewableSelfRevision.Lower
