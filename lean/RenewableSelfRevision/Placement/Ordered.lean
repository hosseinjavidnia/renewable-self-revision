import RenewableSelfRevision.Placement.Rates

/-! Composition rules for ordered limits, preserving the quantifier that
duration tends to infinity for each fixed positive tolerance. -/
noncomputable section
namespace RenewableSelfRevision.Placement.Line
open Finset Filter Real Topology
open scoped Classical

variable {p q u : ℝ → ℕ → ℝ} {a b c : ℝ}

def stage := (𝓝[>] (0:ℝ)).curry (atTop : Filter ℕ)

def Limit (p : ℝ → ℕ → ℝ) (r : ℝ) :=
  0 < r ∧ (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, 0 < p ε n) ∧
  Tendsto (fun z : ℝ × ℕ => logRate (p z.1) z.2) stage (𝓝 (log r))

theorem Limit.ordered (h : Limit p a) : Ordered p a := by
  have hh (x y : ℝ) (hx : x < log a) (hy : log a < y) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      x ≤ liminf (logRate (p ε)) atTop ∧
      liminf (logRate (p ε)) atTop ≤ limsup (logRate (p ε)) atTop ∧
      limsup (logRate (p ε)) atTop ≤ y := by
    have hl := eventually_curry_iff.mp (h.2.2.eventually_const_lt hx)
    have hu := eventually_curry_iff.mp (h.2.2.eventually_lt_const hy)
    filter_upwards [hl,hu] with ε h1 h2
    exact Triangle.between tendsto_const_nhds tendsto_const_nhds
      (h1.mono fun _ h' => h'.le) (h2.mono fun _ h' => h'.le)
  refine ⟨h.2.1,tendsto_order.mpr ⟨?_,?_⟩,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro x hx
    obtain ⟨t,ht,ht'⟩ := exists_between hx
    exact (hh t _ ht' (lt_add_one _)).mono fun _ e => ht.trans_le (e.1.trans e.2.1)
  · intro y hy
    obtain ⟨t,ht,ht'⟩ := exists_between hy
    exact (hh _ t (sub_one_lt _) ht).mono fun _ e => e.2.2.trans_lt ht'
  · intro x hx
    obtain ⟨t,ht,ht'⟩ := exists_between hx
    exact (hh t _ ht' (lt_add_one _)).mono fun _ e => ht.trans_le e.1
  · intro y hy
    obtain ⟨t,ht,ht'⟩ := exists_between hy
    exact (hh _ t (sub_one_lt _) ht).mono fun _ e => (e.2.1.trans e.2.2).trans_lt ht'

theorem Limit.pos (h : Limit p a) : ∀ᶠ z : ℝ × ℕ in stage, 0 < p z.1 z.2 :=
  eventually_curry_iff.mpr (eventually_mem_nhdsWithin.mono fun _ e => h.2.1 _ e)

theorem Limit.mul (hp : Limit p a) (hq : Limit q b) :
    Limit (fun ε n => p ε n * q ε n) (a*b) := by
  refine ⟨mul_pos hp.1 hq.1,fun ε he => ((hp.2.1 ε he).and (hq.2.1 ε he)).mono
    (fun _ e => mul_pos e.1 e.2),?_⟩
  rw [log_mul hp.1.ne' hq.1.ne']
  refine (hp.2.2.add hq.2.2).congr' ?_
  filter_upwards [hp.pos,hq.pos] with z h1 h2
  simp only [logRate,log_mul h1.ne' h2.ne',add_div]

theorem Limit.scale (hp : Limit p a) (hc : 0 < c) : Limit (fun ε => p (c*ε)) a := by
  refine ⟨hp.1,fun ε he => hp.2.1 _ (mul_pos hc he),?_⟩
  have hm : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero,id_eq] using ((tendsto_id (α := ℝ) (x := 𝓝 0)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))).const_mul c
    · filter_upwards [eventually_mem_nhdsWithin] with ε he using mul_pos hc he
  have ht : Tendsto (fun z : ℝ × ℕ => (c*z.1,z.2)) stage stage := by
    intro s hs
    change ∀ᶠ z : ℝ × ℕ in stage, (c*z.1,z.2) ∈ s
    apply eventually_curry_iff.mpr
    exact hm.eventually (eventually_curry_iff.mp hs)
  exact hp.2.2.comp ht

theorem squeeze (hp : Limit p a) (hq : Limit q a)
    (hl : ∀ ε : ℝ, 0 < ε → p ε ≤ᶠ[atTop] u ε)
    (hu : ∀ ε : ℝ, 0 < ε → u ε ≤ᶠ[atTop] q ε) : Limit u a := by
  have hs (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, 0 < u ε n :=
    ((hp.2.1 ε he).and (hl ε he)).mono fun _ h => h.1.trans_le h.2
  refine ⟨hp.1,hs,tendsto_of_tendsto_of_tendsto_of_le_of_le' hp.2.2 hq.2.2 ?_ ?_⟩
  · apply eventually_curry_iff.mpr
    filter_upwards [eventually_mem_nhdsWithin] with ε he
    filter_upwards [hp.2.1 ε he,hl ε he] with n h h' using
      div_le_div_of_nonneg_right (log_le_log h h') (Nat.cast_nonneg _)
  · apply eventually_curry_iff.mpr
    filter_upwards [eventually_mem_nhdsWithin] with ε he
    filter_upwards [hs ε he,hu ε he] with n h h' using
      div_le_div_of_nonneg_right (log_le_log h h') (Nat.cast_nonneg _)

theorem live_limit (b : ℕ) :
    Limit (fun _ n => mass (live b full n) n) (factorB b) :=
  ⟨factorB_pos b,fun _ _ => Eventually.of_forall (live_rate b).1,
    (live_rate b).2.comp (tendsto_snd.mono_left curry_le_prod)⟩

theorem limit {b : ℕ} (hb : 0 < b) :
    Limit (fun ε n => mass (events b ε n) n) (factorA b) := by
  have h := current_first hb
  obtain ⟨c,lo⟩ := lowerA hb
  refine ⟨factorA_pos hb,h.1,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro x hx
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_mem_nhdsWithin,h.2.2.eventually_const_lt hx] with ε he hl
    exact eventually_lt_of_lt_liminf hl
      ((Triangle.log_term _ c).isBoundedUnder_ge.mono_ge ((lo ε he).mono fun _ e => e.2))
  · intro y hy
    apply eventually_curry_iff.mpr
    filter_upwards [eventually_mem_nhdsWithin,h.2.1.eventually_lt_const hy] with ε he hu
    refine eventually_lt_of_limsup_lt hu ?_
    apply (live_rate b).2.isBoundedUnder_le.mono_le
    filter_upwards [h.1 ε he] with n hn
    exact div_le_div_of_nonneg_right (log_le_log hn
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
        (band_live b n (n*ε)))) (by positivity))) (Nat.cast_nonneg _)

end RenewableSelfRevision.Placement.Line
