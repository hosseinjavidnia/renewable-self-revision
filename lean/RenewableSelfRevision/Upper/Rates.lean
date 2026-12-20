import RenewableSelfRevision.Upper.Order
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! The two iterated exponents at each fixed capacity. A zero mass has
rate minus infinity. The tolerance limit exists by monotonicity. -/
noncomputable section
namespace RenewableSelfRevision.Upper
open Markov Markov.Law MeasureTheory Filter Topology
open scoped Classical
variable {S A : Type*} [Fintype A]

def OrderedLower (p : S → List A → ℝ) (F : ℝ → ℝ → S → List A → Prop)
    (base r : ℝ) : Prop :=
  ∀ᶠ B in atTop, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ i,
    Real.exp (n * (base + r/B^2)) ≤ mass p i (F B ε i) n

def Tolerance (F : ℝ → ℝ → S → List A → Prop) : Prop :=
  ∀ B ε η : ℝ, 0 < ε → ε ≤ η → ∀ i w, F B ε i w → F B η i w

def rateOf (n : ℕ) (x : ℝ) : EReal :=
  if 0 < x then ↑(Real.log x / n) else ⊥

theorem rateOf_log {n : ℕ} (hn : 0 < n) (x : ℝ) :
    rateOf n x = ((n:ℝ)⁻¹ : ℝ) * (ENNReal.ofReal x).log := by
  rw [rateOf,ENNReal.log_ofReal]
  by_cases hx : 0 < x
  · rw [if_pos hx,if_neg hx.not_ge,← EReal.coe_mul,div_eq_inv_mul]
  · rw [if_neg hx,if_pos (le_of_not_gt hx)]
    exact (EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))).symm

theorem rateOf_mono (n : ℕ) : Monotone (rateOf n) := by
  intro x y le
  by_cases hx : 0 < x
  · rw [rateOf,rateOf,if_pos hx,if_pos (hx.trans_le le)]
    exact EReal.coe_le_coe (div_le_div_of_nonneg_right (Real.log_le_log hx le) (by positivity))
  · rw [rateOf,if_neg hx]
    exact bot_le

theorem rateOf_exp {n : ℕ} (hn : 0 < n) (a : ℝ) :
    rateOf n (Real.exp (n*a)) = a := by
  rw [rateOf,if_pos (Real.exp_pos _),Real.log_exp,mul_div_cancel_left₀ _ (by positivity)]

variable (p : S → List A → ℝ) (F : ℝ → ℝ → S → List A → Prop) (i : S) (B : ℝ)

def historyRate (ε : ℝ) (n : ℕ) := rateOf n (mass p i (F B ε i) n)
def timeSup (ε : ℝ) := limsup (historyRate p F i B ε) atTop
def timeInf (ε : ℝ) := liminf (historyRate p F i B ε) atTop

def gammaSup := sInf (timeSup p F i B '' Set.Ioi 0)
def gammaInf := sInf (timeInf p F i B '' Set.Ioi 0)

theorem history_mono (hp : ∀ i w, 0 ≤ p i w) (hf : Tolerance F)
    {ε η : ℝ} (he : 0 < ε) (le : ε ≤ η) (n : ℕ) :
    historyRate p F i B ε n ≤ historyRate p F i B η n := by
  apply rateOf_mono
  apply Finset.sum_le_sum
  intro w _
  by_cases h : F B ε i w
  · simp [h,hf B ε η he le i w h]
  · rw [if_neg h]
    split <;> simp [hp]

theorem gammaSup_limit (hp : ∀ i w, 0 ≤ p i w) (hf : Tolerance F) :
    Tendsto (timeSup p F i B) (𝓝[>] 0) (𝓝 (gammaSup p F i B)) := by
  have h : MonotoneOn (timeSup p F i B) (Set.Ioi 0) := by
    intro ε he η _ le
    exact limsup_le_limsup (Filter.Eventually.of_forall (history_mono p F i B hp hf he le))
  exact h.tendsto_nhdsGT (OrderBot.bddBelow _)

theorem gammaInf_limit (hp : ∀ i w, 0 ≤ p i w) (hf : Tolerance F) :
    Tendsto (timeInf p F i B) (𝓝[>] 0) (𝓝 (gammaInf p F i B)) := by
  have h : MonotoneOn (timeInf p F i B) (Set.Ioi 0) := by
    intro ε he η _ le
    exact liminf_le_liminf (Filter.Eventually.of_forall (history_mono p F i B hp hf he le))
  exact h.tendsto_nhdsGT (OrderBot.bddBelow _)

theorem gamma_le : gammaInf p F i B ≤ gammaSup p F i B := by
  refine le_sInf ?_
  rintro _ ⟨ε,he,rfl⟩
  exact le_trans (sInf_le (show timeInf p F i B ε ∈ _ from ⟨ε,he,rfl⟩))
    (liminf_le_limsup (u:=historyRate p F i B ε))

variable {p F}

theorem upper_gamma (hp : ∀ i w, 0 ≤ p i w) (hf : Tolerance F)
    {base r : ℝ} (hu : Ordered p F base r) :
    ∀ᶠ B in atTop, ∀ j, gammaSup p F j B ≤ ((base + r/B^2:ℝ) : EReal) := by
  filter_upwards [hu] with b hb j
  apply le_of_tendsto (gammaSup_limit p F j b hp hf)
  filter_upwards [hb] with ε he
  refine limsup_le_of_le (h:=?_)
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n h hn
  exact (rateOf_mono n (h j)).trans_eq (rateOf_exp hn _)

theorem lower_gamma (hp : ∀ i w, 0 ≤ p i w) (hf : Tolerance F)
    {base r : ℝ} (hl : OrderedLower p F base r) :
    ∀ᶠ B in atTop, ∀ j, ((base + r/B^2:ℝ) : EReal) ≤ gammaInf p F j B := by
  filter_upwards [hl] with b hb j
  apply ge_of_tendsto (gammaInf_limit p F j b hp hf)
  filter_upwards [hb] with ε he
  refine le_liminf_of_le (h:=?_)
  filter_upwards [he,eventually_gt_atTop (0:ℕ)] with n h hn
  exact (rateOf_exp hn _).symm.trans_le (rateOf_mono n (h j))

end RenewableSelfRevision.Upper
