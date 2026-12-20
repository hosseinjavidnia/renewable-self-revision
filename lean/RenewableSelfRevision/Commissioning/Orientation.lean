import RenewableSelfRevision.Commissioning.Bank
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset RenewableSelfRevision.Formation RenewableSelfRevision.Recovery
open scoped Classical

variable {α r C H L : ℝ} {A : Bank} {F : Index → ℝ} {i : Plant}

/-- Relative to a common unlabelled wire, s is the unknown better input
in the catalyst and the already installed detent in the exchange. -/
def jointSuccess (C H L : ℝ) (s b : Bool) :=
  C * race 50 * (if b = s then H*race 5 + L*race 3 else H*race 3 + L*race 5) / 2

def located (i : Plant) (s : Bool) (F : Index → ℝ) :=
  i = .catalyst → ∃ C H L, 0.999 < C ∧ 0.999 < H ∧ L < 0.00045 ∧
    ∀ b, |F (.inl b) - jointSuccess C H L s b| ≤ 0.002

def install (i : Plant) (old : Bool) (y : Index → ℚ) : Bool :=
  match i with
  | .catalyst => decide (y (.inl false) < y (.inl true))
  | .exchange => old

theorem compared {s : Bool} (hr : r ≤ 0.005) (h : close A r F) (c : Cost α r)
    {x : History A c.n} (hx : sound A (α/148) x)
    (hu : 0.999 < C) (hh : 0.999 < H) (hl : L < 0.00045)
    (hf : ∀ b, |F (.inl b) - jointSuccess C H L s b| ≤ 0.002) :
    read A c.q x (.inl (!s)) < read A c.q x (.inl s) := by
  have he (b) : |(read A c.q x (.inl b):ℝ)-jointSuccess C H L s b| ≤ 0.002+0.005 :=
    (abs_sub_le _ (F (.inl b)) _).trans
      ((add_le_add (accurate A h c hx _).2 (hf b)).trans (by linarith))
  rw [←Rat.cast_lt (K:=ℝ)]
  apply Calibration.polarity hu hh hl _ (he s) (he (!s))
  simp [jointSuccess]
  ring

theorem installed {s : Bool} (hr : r ≤ 0.005) (h : close A r F) (c : Cost α r)
    {x : History A c.n} (hx : sound A (α/148) x) (hi : located i s F)
    (old : Bool) (ho : i = .exchange → old = s) :
    install i old (read A c.q x) = s := by
  cases i with
  | exchange => exact ho rfl
  | catalyst =>
    obtain ⟨C,H,L,hu,hh,hl,hf⟩ := hi rfl
    have hc := compared hr h c hx hu hh hl hf
    cases s
    · simp [install];exact hc.le
    simp [install];exact hc

/-- An instrument with an unobserved signed end state and a readout flag.
No report makes both counters zero. A missing readout after a complete
report still contributes to the denominator. -/
structure Censor (A : Arm) where
  seen : A.amount.S → Bool
  endpoint : A.amount.S → ℝ
  price : ∀ z, |endpoint z| ≤ 1
  wiring : ∀ z, A.amount.v z =
    if A.live z && seen z then endpoint z else 0

namespace Censor
variable {B : Arm} (d : Censor B)

def missed := ∑ z, B.amount.p z * (if B.live z && !d.seen z then (1:ℝ) else 0)
def full := ∑ z, B.amount.p z * (if B.live z then d.endpoint z else 0)

theorem extremes : |B.amount.value - d.full| ≤ d.missed := by
  unfold RenewableSelfRevision.Commit.Device.value RenewableSelfRevision.Predictor.expectation full
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  apply sum_le_sum
  intro z _
  rw [←mul_sub,abs_mul,abs_of_nonneg (B.amount.ok.nn z),d.wiring]
  apply mul_le_mul_of_nonneg_left _ (B.amount.ok.nn z)
  cases hz : B.live z <;> cases hs : d.seen z <;> simp [d.price]

theorem conditional {v : ℝ} (hb : 0.25 ≤ B.pulse.value)
    (hmiss : d.missed ≤ r/4 * B.pulse.value)
    (hf : |d.full/B.pulse.value-v| ≤ r/4) :
    |B.amount.value/B.pulse.value-v| ≤ r/2 := by
  refine (abs_sub_le _ (d.full/B.pulse.value) _).trans ?_
  have hp : 0 < B.pulse.value := by linarith
  rw [←sub_div,abs_div,abs_of_pos hp]
  exact ((add_le_add ((div_le_iff₀ hp).mpr (d.extremes.trans hmiss)) hf).trans_eq (by ring))

end Censor
end RenewableSelfRevision.Commissioning
