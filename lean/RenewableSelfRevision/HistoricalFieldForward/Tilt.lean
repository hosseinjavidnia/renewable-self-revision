import RenewableSelfRevision.HistoricalFieldForward.Exposure

/-! A likelihood identity for the actual sector measures after multiplying
the intensities by a constant. Marks and motions are kept unchanged. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalFieldForward
open MeasureTheory ProbabilityTheory Filter Set Topology Real
open scoped ENNReal
open HistoricalFieldClosure
namespace Tilt
variable {H : Type*} [MeasurableSpace H] (L : Interlace H) (θ : ℝ)

def scaled : Interlace H where
  now := L.now
  advance := L.advance
  rate y := exp θ * L.rate y
  B := exp θ * L.B
  mark := L.mark
  hn := L.hn
  ha := L.ha
  hr := measurable_const.mul L.hr
  clock := L.clock
  start := L.start
  restart := L.restart
  hc x := continuous_const.mul (L.hc x)
  bound x := ⟨mul_nonneg (exp_pos _).le (L.bound x).1,
    mul_le_mul_of_nonneg_left (L.bound x).2 (exp_pos _).le⟩
  prob := L.prob
  mark_time := L.mark_time

structure Tracks (Q : H → Prop) (N A : H → ℝ) : Prop where
  flow : ∀ x t, Q x → L.now x ≤ t → Q (L.advance x t)
  same : ∀ x t, Q x → L.now x ≤ t → N (L.advance x t) = N x
  charge : ∀ x t, Q x → L.now x ≤ t → A (L.advance x t) =
    A x + ∫ s in Ioc (L.now x) t, L.intensity x s
  jump : ∀ x s, Q x → L.now x < s → 0 < L.intensity x s → ∀ᵐ y ∂L.mark (L.advance x s),
    Q y ∧ N y = N x+1 ∧ A y = A (L.advance x s)

def weight (N A : H → ℝ) (x : H) := ENNReal.ofReal
  (exp (θ*N x - (exp θ-1)*A x))

variable {Q : H → Prop} {N A : H → ℝ} (h : Tracks L Q N A)
include h

theorem nojump (x : H) (hx : Q x) {t : ℝ} (ht : L.now x ≤ t) :
    L.W x t * weight θ N A (L.advance x t) =
      weight θ N A x * (scaled L θ).W x t := by
  have he : (scaled L θ).R x t =
      exp (-(exp θ * ∫ s in Ioc (L.now x) t, L.intensity x s)) := by
    rw [← integral_const_mul]
    rfl
  unfold Interlace.W weight
  rw [← ENNReal.ofReal_mul (show 0 ≤ L.R x t from (exp_pos _).le),
    ← ENNReal.ofReal_mul (exp_pos _).le,he,Interlace.R,h.same x t hx ht,
    h.charge x t hx ht,← exp_add,← exp_add]
  congr 2
  ring

theorem event (x : H) (hx : Q x) {s : ℝ} (hs : L.now x < s) (hpos : 0 < L.intensity x s) :
    ∀ᵐ y ∂L.mark (L.advance x s), Q y ∧
      L.p x s * weight θ N A y = weight θ N A x * (scaled L θ).p x s := by
  filter_upwards [h.jump x s hx hs hpos] with y hy
  refine ⟨hy.1,?_⟩
  have he : weight θ N A y = weight θ N A (L.advance x s) * ENNReal.ofReal (exp θ) := by
    unfold weight
    rw [hy.2.1,hy.2.2,h.same x s hx hs.le,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    congr 2
    ring
  have h₁ (S : Interlace H) : S.p x s = S.W x s * ENNReal.ofReal (S.intensity x s) :=
    ENNReal.ofReal_mul (show 0 ≤ S.R x s from (exp_pos _).le)
  rw [h₁,h₁,he,show (scaled L θ).intensity x s = exp θ * L.intensity x s from rfl,
    ENNReal.ofReal_mul (exp_pos _).le]
  calc
    _ = L.W x s * weight θ N A (L.advance x s) *
        (ENNReal.ofReal (exp θ) * ENNReal.ofReal (L.intensity x s)) := by ac_rfl
    _ = _ := by rw [nojump L θ h x hx hs.le,mul_assoc]

end Tilt

end RenewableSelfRevision.HistoricalFieldForward
