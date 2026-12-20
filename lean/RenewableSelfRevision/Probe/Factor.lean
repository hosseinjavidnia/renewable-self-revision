import RenewableSelfRevision.Probe.Quiet

/-! Express the result directly for the service factor, defined by the
upper limit of the physical mass to the reciprocal history length. -/
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology Set Upper Markov Markov.Law Real
open scoped Classical
variable {Z A : Type*} [Fintype A] {p : Z → List A → ℝ}
  {F : ℝ → Z → List A → Prop} {R r P : ℝ}

def factor (p : Z → List A → ℝ) (F : ℝ → Z → List A → Prop) (B : ℝ) (i : Z) :=
  Perron.Block.factor (mass p i (F B i))

theorem mass_positive (h : ∀ i w, 0 ≤ p i w) (i : Z) (f : List A → Prop) (n : ℕ) :
    0 ≤ mass p i f n :=
  Finset.sum_nonneg fun w _ => by split <;> [apply h; exact le_rfl]

theorem root_exp {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (exp (n*x))^(1/(n:ℝ)) = exp x := by
  rw [exp_nat_mul,one_div,pow_rpow_inv_natCast (exp_pos x).le hn.ne']

theorem raw_upper (hp : ∀ i w, 0 ≤ p i w) (hu : Ordered p (flat F) (log R) r) :
    ∀ᶠ B in atTop, ∀ i, ∀ᶠ n : ℕ in atTop,
      mass p i (F B i) n ^ (1 / (n:ℝ)) ≤ exp (log R + r/B^2) := by
  filter_upwards [hu] with B hB i
  obtain ⟨_,he⟩ := hB.exists
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n hh hn
  exact (rpow_le_rpow (mass_positive hp i (F B i) n) (hh i)
    (div_nonneg zero_le_one (Nat.cast_nonneg _))).trans_eq (root_exp hn _)

theorem factor_upper (hp : ∀ i w, 0 ≤ p i w) (hu : Ordered p (flat F) (log R) r) :
    ∀ᶠ B in atTop, ∀ i, factor p F B i ≤ exp (log R + r/B^2) := by
  filter_upwards [raw_upper hp hu] with B hB i
  exact limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun n =>
      rpow_nonneg (mass_positive hp i (F B i) n) _)) (hB i)

theorem factor_lower (h : Bounds p (flat F) (log R) P) (hr : r < P) :
    ∀ᶠ B in atTop, ∀ i, exp (log R + r/B^2) ≤ factor p F B i := by
  filter_upwards [raw_upper h.nn (h.upper _ (lt_add_one P)),h.lower r hr] with B hB hl i
  obtain ⟨_,he⟩ := hl.exists
  refine le_limsup_of_le ⟨_,hB i⟩ ?_
  intro b hb
  obtain ⟨n,⟨hh,hn⟩,hle⟩ := ((he.and (eventually_gt_atTop (0:ℕ))).and hb).exists
  exact (root_exp hn _).symm.trans_le ((rpow_le_rpow (exp_pos _).le (hh i)
    (div_nonneg zero_le_one (Nat.cast_nonneg _))).trans hle)

theorem factor_pos (h : Bounds p (flat F) (log R) P) :
    ∀ᶠ B in atTop, ∀ i, 0 < factor p F B i := by
  filter_upwards [factor_lower h (sub_lt_self P one_pos)] with B hB i
  exact (exp_pos _).trans_le (hB i)

theorem scaled_low {x B : ℝ} (hR : 0 < R) (hB : 0 < B) (hx : 0 < x)
    (h : x ≤ exp (log R + r/B^2)) : -r ≤ B^2 * log (R/x) := by
  rw [log_div hR.ne' hx.ne',← div_le_iff₀' (sq_pos_of_pos hB),neg_div]
  linarith [(log_le_iff_le_exp hx).mpr h]

theorem factor_limit (hR : 0 < R) (h : Bounds p (flat F) (log R) P) (j : ℝ → Z) :
    Tendsto (fun B => B^2 * log (R/factor p F B (j B))) atTop (𝓝 (-P)) := by
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨r,hr,hr'⟩ := exists_between (show P < -l by linarith)
    filter_upwards [factor_pos h,factor_upper h.nn (h.upper r hr),eventually_gt_atTop (0:ℝ)]
      with B hp hb hB
    exact lt_of_lt_of_le (by linarith : l < -r) (scaled_low hR hB (hp _) (hb _))
  · intro u hu
    obtain ⟨r,hr,hr'⟩ := exists_between (show -u < P by linarith)
    filter_upwards [factor_pos h,factor_lower h hr',eventually_gt_atTop (0:ℝ)] with B hp hb hB
    have hh := (le_log_iff_exp_le (hp (j B))).mpr (hb _)
    refine lt_of_le_of_lt ?_ (show -r < u by linarith)
    rw [log_div hR.ne' (hp _).ne',← le_div_iff₀' (sq_pos_of_pos hB),neg_div]
    linarith

def scaled (R B x : ℝ) : EReal :=
  if 0 < x then ↑(B^2 * log (R/x)) else ⊤

theorem divergent (hR : 0 < R) (hp : ∀ i w, 0 ≤ p i w)
    (hu : ∀ r : ℝ, Ordered p (flat F) (log R) r) (j : ℝ → Z) :
    Tendsto (fun B => scaled R B (factor p F B (j B))) atTop (𝓝 ⊤) := by
  apply EReal.tendsto_nhds_top_iff_real.mpr
  intro x
  filter_upwards [factor_upper hp (hu (-(x+1))),eventually_gt_atTop (0:ℝ)] with B hb hB
  unfold scaled
  split
  · rename_i h
    exact EReal.coe_lt_coe_iff.mpr ((show x < - -(x+1) by linarith).trans_le
      (scaled_low hR hB h (hb _)))
  · exact EReal.coe_lt_top x
end RenewableSelfRevision.Probe
