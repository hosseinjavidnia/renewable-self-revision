import RenewableSelfRevision.Upper.Capacity

/-! Ordered rates for an unconditional mass, allowing a different entry
law, prefix length, and terminal test at each installed capacity. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Entry
open Filter Finset Real Upper
open scoped Topology Classical

abbrev Experiment := ℝ → ℝ → ℕ → ℝ

variable (Z : Experiment)

def higher (B ε : ℝ) : EReal := limsup (fun n => rateOf n (Z B ε n)) atTop
def lower (B ε : ℝ) : EReal := liminf (fun n => rateOf n (Z B ε n)) atTop
def gammaHi (B : ℝ) := sInf (higher Z B '' Set.Ioi 0)
def gammaLo (B : ℝ) := sInf (lower Z B '' Set.Ioi 0)

def Growing : Prop :=
  ∀ᶠ B in atTop, ∀ ε η : ℝ, 0 < ε → ε ≤ η → ∀ n : ℕ, Z B ε n ≤ Z B η n

def EventuallyAbove (b r : ℝ) :=
  ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop,
    exp (n * (b + r/B^2)) ≤ Z B ε n

def EventuallyBelow (b r : ℝ) :=
  ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop,
    Z B ε n ≤ exp (n * (b + r/B^2))

structure Estimates (b c : ℝ) : Prop where
  mono : Growing Z
  upper : ∀ a, c < a → EventuallyBelow Z b a
  lower : ∀ a, a < c → EventuallyAbove Z b a

theorem limits (h : Growing Z) :
    ∀ᶠ B in atTop,
      Tendsto (higher Z B) (𝓝[>] 0) (𝓝 (gammaHi Z B)) ∧
      Tendsto (lower Z B) (𝓝[>] 0) (𝓝 (gammaLo Z B)) := by
  filter_upwards [h] with B hb
  have hm : MonotoneOn (higher Z B) (Set.Ioi 0) := fun ε he η _ hε =>
    limsup_le_limsup (Eventually.of_forall fun n => rateOf_mono n (hb ε η he hε n))
  have hl : MonotoneOn (lower Z B) (Set.Ioi 0) := fun ε he η _ hε =>
    liminf_le_liminf (Eventually.of_forall fun n => rateOf_mono n (hb ε η he hε n))
  exact ⟨hm.tendsto_nhdsGT (OrderBot.bddBelow _),hl.tendsto_nhdsGT (OrderBot.bddBelow _)⟩

theorem ordered (B : ℝ) : gammaLo Z B ≤ gammaHi Z B := by
  apply le_sInf
  rintro _ ⟨ε,he,rfl⟩
  exact le_trans (sInf_le (show lower Z B ε ∈ _ from ⟨ε,he,rfl⟩))
    (liminf_le_limsup (u := fun n => rateOf n (Z B ε n)))

variable {Z} {b c a d : ℝ}

theorem Estimates.interval (h : Estimates Z b c) (ha : a < c) (hd : c < d) :
    ∀ᶠ B in atTop, ∀ x, gammaLo Z B ≤ x → x ≤ gammaHi Z B →
      finiteRate x ∧ b + a/B^2 ≤ x.toReal ∧ x.toReal ≤ b + d/B^2 := by
  filter_upwards [limits Z h.mono,h.lower a ha,h.upper d hd] with B ht hl hu x hx hy
  refine finite_between (le_trans ?_ hx) (le_trans hy ?_)
  · apply ge_of_tendsto ht.2
    filter_upwards [hl] with ε he
    refine le_liminf_of_le (h := ?_)
    filter_upwards [he,eventually_gt_atTop 0] with n hn hp
    exact (rateOf_exp hp _).symm.trans_le (rateOf_mono n hn)
  · apply le_of_tendsto ht.1
    filter_upwards [hu] with ε he
    refine limsup_le_of_le (h := ?_)
    filter_upwards [he,eventually_gt_atTop 0] with n hn hp
    exact (rateOf_mono n hn).trans_eq (rateOf_exp hp _)

theorem Estimates.loss (h : Estimates Z b c) (x : ℝ → EReal)
    (hx : ∀ B, gammaLo Z B ≤ x B ∧ x B ≤ gammaHi Z B) :
    Tendsto (fun B => B^2 * (b - (x B).toReal)) atTop (𝓝 (-c)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h.interval (a := c-ε/2) (d := c+ε/2) (by linarith) (by linarith),
    eventually_gt_atTop (0:ℝ)] with B hB hp
  obtain ⟨_,hl,hu⟩ := hB _ (hx B).1 (hx B).2
  have h1 := (div_le_iff₀ (sq_pos_of_pos hp)).mp (le_sub_iff_add_le'.mpr hl)
  have h2 := (le_div_iff₀ (sq_pos_of_pos hp)).mp (sub_le_iff_le_add'.mpr hu)
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem Estimates.capacity (h : Estimates Z b c) :
    (∀ᶠ B in atTop, finiteRate (gammaHi Z B) ∧ finiteRate (gammaLo Z B)) ∧
    Tendsto (fun B => B^2 * (b - (gammaHi Z B).toReal)) atTop (𝓝 (-c)) ∧
    Tendsto (fun B => B^2 * (b - (gammaLo Z B).toReal)) atTop (𝓝 (-c)) := by
  refine ⟨?_,h.loss _ (fun B => ⟨ordered Z B,le_rfl⟩),h.loss _ (fun B => ⟨le_rfl,ordered Z B⟩)⟩
  filter_upwards [h.interval (a := c-1) (d := c+1) (by linarith) (by linarith)] with B hB
  exact ⟨(hB _ (ordered Z B) le_rfl).1,(hB _ le_rfl (ordered Z B)).1⟩

end RenewableSelfRevision.Entry
