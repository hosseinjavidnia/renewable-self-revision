import RenewableSelfRevision.Formation.History
import RenewableSelfRevision.Supply.One

noncomputable section
namespace RenewableSelfRevision.Tenure
open Matrix Filter Topology Formation Predictor Sparse
open scoped Classical Matrix.Norms.Operator

structure Slot where
  ξ : ℝ
  b : ℝ
  u : ℝ
  q : ℝ
  γ : ℝ
  hξ : ξ ∈ Set.Ioo (0:ℝ) 1
  hb : b ∈ Set.Icc (0:ℝ) 1
  hu : u ∈ Set.Icc (0:ℝ) 1
  hq : q ∈ Set.Icc (0:ℝ) 1
  hg : γ ∈ Set.Icc (0:ℝ) 1

namespace Slot
variable (K : Slot)
def law := RenewableSelfRevision.Supply.one K.b K.u K.γ K.q
def c := 1-K.ξ*K.b*(1-K.q)
def den := K.c*(1-K.ξ*(1-K.u)*K.b)-K.ξ*K.u*K.γ*K.q
def time := (K.c+K.ξ*K.u*K.γ*(1-K.q))/K.den
def threshold (T : ℝ) :=
  K.c*(T*(1-K.ξ*(1-K.u)*K.b)-1)/(K.ξ*K.u*(1-K.q+K.q*T))

theorem sub : Subkernel K.law := by
  obtain ⟨hb,hb'⟩ := K.hb
  obtain ⟨hu,hu'⟩ := K.hu
  obtain ⟨hq,hq'⟩ := K.hq
  obtain ⟨hg,hg'⟩ := K.hg
  have hc := sub_nonneg.mpr hu'
  have hr := sub_nonneg.mpr hq'
  constructor
  · intro i j
    cases i <;> cases j <;> simp [law,RenewableSelfRevision.Supply.one] <;> positivity
  intro i
  cases i <;> simp [law,RenewableSelfRevision.Supply.one]
  · linarith
  linarith [mul_le_of_le_one_right hc hb',mul_le_of_le_one_right hu hg']

theorem pos : 0 < K.den := by
  have he := K.hξ.1
  have hx : 0 < 1-K.ξ := sub_pos.mpr K.hξ.2
  have hb : 0 < 1-K.ξ*K.b :=
    sub_pos.mpr ((mul_le_of_le_one_right he.le K.hb.2).trans_lt K.hξ.2)
  have hc : 0 < K.c := by
    unfold c
    linarith [mul_nonneg (mul_nonneg he.le K.hb.1) K.hq.1]
  have hw : 1-K.ξ*K.b*(1-K.q) ≥ 1-K.ξ*(1-K.q) := by
    linarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right he.le K.hb.2)
      (sub_nonneg.mpr K.hq.2)]
  have hp := mul_le_of_le_one_right (mul_nonneg he.le K.hq.1) K.hg.2
  have hr : 0 < K.c-K.ξ*K.γ*K.q := by unfold c; linarith
  unfold den
  rcases K.hu.1.eq_or_lt with hz|hh
  · rw [←hz]
    simpa using mul_pos hc hb
  linarith [mul_pos hh hr,mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr K.hu.2)) hb.le]

theorem formula :
    (visits (K.ξ • K.law) *ᵥ 1) true = K.time := by
  have hn := eroded ⟨K.hξ.1.le,K.hξ.2⟩ K.sub
  let f := visits (K.ξ • K.law) *ᵥ 1
  have he : f = 1+K.ξ • (K.law *ᵥ f) := by
    change visits _ *ᵥ _ = _
    conv_lhs => rw [(@RenewableSelfRevision.Formation.renewal Bool _ _ instDecidableEqBool hn).2,add_mulVec,one_mulVec,←mulVec_mulVec,smul_mulVec]
  have h0 := congrFun he false
  have h1 := congrFun he true
  simp only [Pi.add_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul,law,RenewableSelfRevision.Supply.one,
    mulVec,dotProduct,Matrix.of_apply] at h0 h1
  simp at h0 h1
  change f true = K.time
  rw [time,eq_div_iff K.pos.ne',den,c]
  linear_combination K.ξ*K.u*K.γ*(1-K.q)*h0 + (1-K.ξ*K.b*(1-K.q))*h1

theorem beats {T : ℝ} (ht : 0 < T) (hu : 0 < K.u) :
    T < K.time ↔ K.threshold T < K.γ := by
  have hq : 0 < 1-K.q+K.q*T := by
    rcases K.hq.1.eq_or_lt with h|h
    · simp [←h]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr K.hq.2) (mul_pos h ht)
  rw [time,lt_div_iff₀ K.pos,threshold,div_lt_iff₀ (mul_pos (mul_pos K.hξ.1 hu) hq),den]
  constructor <;> intro h <;> linarith

end Slot
end RenewableSelfRevision.Tenure
