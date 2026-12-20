import RenewableSelfRevision.Transport.Criterion

/-! Interface from unnormalized critical service estimates on the lifted
law to normalized physical loss. -/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Transport
open Markov Markov.Law Reserve Filter Finset Perron Perron.Block Real
open scoped Classical Topology
variable {S A V : Type*} [Fintype A] [Fintype S] [Nonempty S] [Fintype V]
    (P : Block S A) (R : Routes P.eigen.law V) (o : S)

def LowerService (χ : ℝ) : Prop :=
  ∀ r : ℝ, r < -χ → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ B in atTop, ∀ n : ℕ, c * exp ((n:ℝ)*(r/B^2)) ≤ shadow P R o B n

def UpperService (χ : ℝ) : Prop :=
  ∀ r : ℝ, -χ < r → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ B in atTop, ∀ n : ℕ, shadow P R o B n ≤ c * exp ((n:ℝ)*(r/B^2))

theorem lower_rate_suffices {r c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ B in atTop, ∀ n : ℕ, c * exp ((n:ℝ)*(r/B^2)) ≤ shadow P R o B n) :
    criticalLower P R o := by
  refine ⟨-r,?_⟩
  filter_upwards [h] with B hB
  refine ⟨c,hc,fun n => ?_⟩
  rw [neg_div,neg_neg,mul_comm (r/_)]
  exact hB n

theorem service_suffices {χ : ℝ} (h : LowerService P R o χ) : criticalLower P R o := by
  obtain ⟨c,hc,h⟩ := h (-χ-1) (by linarith)
  exact lower_rate_suffices P R o hc h

theorem physical_critical {χ : ℝ} (h : R.Cut)
    (hl : LowerService P R o χ) (hu : UpperService P R o χ)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ B in atTop, ∀ n : ℕ,
      C⁻¹ * exp (-((χ+δ)/B^2)*n) ≤ survival P R o B n / P.eigen.root^n ∧
      survival P R o B n / P.eigen.root^n ≤ C * exp (-((χ-δ)/B^2)*n) := by
  obtain ⟨a,ha,hA⟩ := hl (-(χ+δ)) (by linarith)
  obtain ⟨b,_,hB⟩ := hu (-(χ-δ)) (by linarith)
  let c := P.distortion⁻¹ * a
  let C := max 1 (max c⁻¹ (P.distortion * b))
  have hD : 0 < P.distortion := zero_lt_one.trans_le P.distortion_ge
  have hc : 0 < c := mul_pos (inv_pos.mpr hD) ha
  have hC : 1 ≤ C := le_max_left _ _
  have h1 : C⁻¹ ≤ c := by
    exact (inv_le_comm₀ (zero_lt_one.trans_le hC) hc).mpr
      ((le_max_left _ _).trans (le_max_right _ _))
  have h2 : P.distortion * b ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  filter_upwards [hA,hB,physical_transfer P R o h] with B hA hB ht
  intro n
  constructor
  · have hh := (mul_le_mul_of_nonneg_left (hA n) (inv_nonneg.mpr hD.le)).trans (ht n).1
    rw [← mul_assoc,neg_div,mul_comm (n:ℝ)] at hh
    exact (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans hh
  · have hh := (ht n).2.trans (mul_le_mul_of_nonneg_left (hB n) hD.le)
    rw [← mul_assoc P.distortion b,neg_div,mul_comm (n:ℝ)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)

theorem physical_critical_loss {χ : ℝ} (h : R.Cut)
    (hl : LowerService P R o χ) (hu : UpperService P R o χ)
    {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ B in atTop, 0 < factor (survival P R o B) ∧
      χ-δ ≤ B^2 * log (P.eigen.root / factor (survival P R o B)) ∧
      B^2 * log (P.eigen.root / factor (survival P R o B)) ≤ χ+δ := by
  obtain ⟨C,hC,hb⟩ := physical_critical P R o h hl hu hd
  have hc := zero_lt_one.trans_le hC
  filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with B hb hp
  obtain ⟨h0,h1,h2⟩ := loss_bounds P.eigen.pos (inv_pos.mpr hc) hc hb
  exact ⟨h0,(div_le_iff₀' (pow_pos hp 2)).mp h1,(le_div_iff₀' (pow_pos hp 2)).mp h2⟩

theorem physical_critical_limit {χ : ℝ} (h : R.Cut)
    (hl : LowerService P R o χ) (hu : UpperService P R o χ) :
    Tendsto (fun B => B^2 * log (P.eigen.root / factor (survival P R o B))) atTop (𝓝 χ) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨δ,hd,hδ⟩ := exists_between (sub_pos.mpr ha)
    filter_upwards [physical_critical_loss P R o h hl hu hd] with B hb
    exact lt_of_lt_of_le (by linarith) hb.2.1
  · intro b hb
    obtain ⟨δ,hd,hδ⟩ := exists_between (sub_pos.mpr hb)
    filter_upwards [physical_critical_loss P R o h hl hu hd] with B h
    exact lt_of_le_of_lt h.2.2 (by linarith)

end RenewableSelfRevision.Transport
