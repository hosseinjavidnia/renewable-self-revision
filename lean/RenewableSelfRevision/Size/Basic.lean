import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace RenewableSelfRevision.Size
open Set Filter Topology Real
open scoped Classical
variable {p : ℕ → ℝ} {κ γ : ℝ} {F : ℕ → ℕ → ℝ} {b : ℕ → ℝ}

structure Formation (p : ℕ → ℝ) (κ γ : ℝ) : Prop where
  shape : 0 < γ
  scale : 0 < κ
  nn : ∀ B, 0 ≤ p B
  zero : p 0 = 0
  pos : ∀ᶠ B in atTop, 0 < p B
  rate : Tendsto (fun B => -log (p B)/(B:ℝ)^γ) atTop (𝓝 κ)

def preload (p : ℕ → ℝ) (γ k : ℝ) (B : ℕ) := p B * exp (k * (B:ℝ)^γ)

theorem Formation.price (h : Formation p κ γ) {k : ℝ} (hk : k < κ) :
    Summable (preload p γ k) := by
  obtain ⟨l,hl,hl'⟩ := exists_between hk
  have hn := (isLittleO_log_rpow_atTop h.shape).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs : Summable (fun n : ℕ => (n:ℝ)^(-2:ℝ)) :=
    summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_norm_bounded_eventually hs
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h.pos,h.rate.eventually_const_lt hl',
    hn.eventually_lt_const (show 0 < (l-k)/2 by linarith), eventually_gt_atTop (0:ℕ)]
    with B hp hh hu hb
  have hB : 0 < (B:ℝ) := by exact_mod_cast hb
  have ht := rpow_pos_of_pos hB γ
  have hc := (lt_div_iff₀ ht).mp hh
  have hu' := (div_lt_iff₀ ht).mp hu
  rw [preload,Real.norm_eq_abs,abs_of_pos (mul_pos hp (exp_pos _)),
    ← exp_log hp,← exp_add,rpow_def_of_pos hB (-2),exp_le_exp]
  linarith

theorem Formation.summable (h : Formation p κ γ) : Summable p := by
  exact (h.price h.scale).congr (fun B => by simp [preload])

theorem Formation.mul_const (h : Formation p κ γ) {c : ℝ} (hc : 0 < c) :
    Formation (fun B => c*p B) κ γ := by
  refine ⟨h.shape,h.scale,fun B => mul_nonneg hc.le (h.nn B),by simp [h.zero],
    h.pos.mono (fun _ hp => mul_pos hc hp),?_⟩
  have ht := (tendsto_rpow_atTop h.shape).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := h.rate.sub (ht.const_div_atTop (log c))
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [h.pos] with B hp
  dsimp
  rw [Real.log_mul hc.ne' hp.ne']
  ring

structure Service (F : ℕ → ℕ → ℝ) : Prop where
  nn : ∀ B n, 0 ≤ F B n
  bounded : ∃ c : ℝ, 0 < c ∧ ∀ B n, F B n ≤ c

def mix (p : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (n : ℕ) := ∑' B, p B * F B n

def selected (p : ℕ → ℝ) (F : ℕ → ℕ → ℝ) (n : ℕ) (s : Set ℕ) :=
  ∑' B, s.indicator (fun B => p B * F B n) B

theorem Formation.finite (h : Formation p κ γ) (hf : Service F) (n : ℕ) :
    Summable (fun B => p B * F B n) := by
  obtain ⟨c,_,hu⟩ := hf.bounded
  exact Summable.of_nonneg_of_le (fun B => mul_nonneg (h.nn _) (hf.nn _ _))
    (fun B => mul_le_mul_of_nonneg_left (hu B n) (h.nn _)) (h.summable.mul_right c)

theorem Formation.one_size (h : Formation p κ γ) (hf : Service F) (n B : ℕ) :
    p B * F B n ≤ mix p F n :=
  (h.finite hf n).le_tsum B (fun _ _ => mul_nonneg (h.nn _) (hf.nn _ _))

theorem Formation.ceiling (h : Formation p κ γ) (hf : Service F) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, mix p F n ≤ c := by
  obtain ⟨c,hc,hu⟩ := hf.bounded
  refine ⟨max 1 ((∑' B, p B)*c),lt_max_of_lt_left zero_lt_one,fun n => ?_⟩
  apply le_trans _ (le_max_right _ _)
  rw [← h.summable.tsum_mul_right]
  exact (h.finite hf n).tsum_le_tsum (fun B =>
    mul_le_mul_of_nonneg_left (hu B n) (h.nn _)) (h.summable.mul_right _)

theorem Formation.selected_nonneg (h : Formation p κ γ) (hf : Service F) (n : ℕ) (s : Set ℕ) :
    0 ≤ selected p F n s :=
  tsum_nonneg fun B => by
    by_cases hB : B ∈ s
    · rw [indicator_of_mem hB];exact mul_nonneg (h.nn _) (hf.nn _ _)
    · rw [indicator_of_notMem hB]

theorem selected_univ (n : ℕ) : selected p F n univ = mix p F n := by
  simp [selected,mix]



theorem Formation.sum_bound (h : Formation p κ γ) (hf : Service F) {k : ℝ} (hk : k < κ)
    {s : ℕ → Set ℕ} {u : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (hu : ∀ᶠ n in atTop, ∀ B ∈ s n, F B n ≤ C * exp (k * (B:ℝ)^γ - u n)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, selected p F n (s n) ≤ c * exp (-u n) := by
  let c := (∑' B, preload p γ k B)*C
  refine ⟨max 1 c,lt_max_of_lt_left zero_lt_one,?_⟩
  filter_upwards [hu] with n hn
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  unfold c
  rw [mul_assoc,← (h.price hk).tsum_mul_right]
  refine ((h.finite hf n).indicator _).tsum_le_tsum (fun B => ?_)
    ((h.price hk).mul_right _)
  by_cases hb : B ∈ s n
  · rw [indicator_of_mem hb,preload,mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hn B hb).trans_eq ?_) (h.nn _)
    rw [sub_eq_add_neg,exp_add]
    ring
  · rw [indicator_of_notMem hb,preload]
    exact mul_nonneg (mul_nonneg (h.nn _) (exp_pos _).le) (mul_pos hc (exp_pos _)).le

def pick (b : ℕ → ℝ) (x : ℝ) (n : ℕ) := ⌈x*b n⌉₊

theorem pick_limit (hb : Tendsto b atTop atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => (pick b x n:ℝ)/b n) atTop (𝓝 x) :=
  (tendsto_nat_ceil_mul_div_atTop hx.le).comp hb

theorem pick_grows (hb : Tendsto b atTop atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (pick b x) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [(hb.const_mul_atTop hx).eventually (eventually_ge_atTop (N:ℝ))]
    with n hn
  exact_mod_cast hn.trans (Nat.le_ceil _)

theorem speed_grows (hb : Tendsto b atTop atTop) (hg : 0 < γ) :
    Tendsto (fun n => b n ^ γ) atTop atTop := (tendsto_rpow_atTop hg).comp hb

theorem Formation.selected_price (h : Formation p κ γ) (hb : Tendsto b atTop atTop)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => -log (p (pick b x n))/b n ^ γ) atTop (𝓝 (κ*x^γ)) := by
  have hh := (h.rate.comp (pick_grows hb hx)).mul
    ((pick_limit hb hx).rpow_const (Or.inr h.shape.le))
  refine hh.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0),
    (pick_grows hb hx).eventually (eventually_gt_atTop 0)] with n hn hN
  simp only [Function.comp_apply,div_rpow (Nat.cast_nonneg _) hn.le]
  have h0 := rpow_pos_of_pos (show 0 < (pick b x n:ℝ) by exact_mod_cast hN) γ
  have h1 := rpow_pos_of_pos hn γ
  field_simp


end RenewableSelfRevision.Size
