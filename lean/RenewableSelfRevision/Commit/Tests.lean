import RenewableSelfRevision.Commit.Installation
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open Act RenewableSelfRevision.Predictor
namespace Integrated
variable {R : Design} {D : Instruments} {n : ℕ} {δ : ℝ} {y : Board}

open RenewableSelfRevision.Latches Anchor.Query
variable {d : ℝ} {p : Trial}

def bed := Axis.tank 2000 (by decide)

structure Test (R : Design) (d : ℝ) (p : Trial) : Prop where
  active : R.active = 2000
  forecast : 0 < R.t
  units : 0 < R.e ∧ (R.h:ℝ) ∈ Ioc (0:ℝ) 1 ∧ 0 < R.r
  focus : (R.signStep:ℝ) ∈ Ioc (0:ℝ) (1/2) ∧ 0 < R.tolerance ∧ 0 < R.gap ∧ (R.gap:ℝ) < 1/100
  accuracy : 0 < R.risk ∧ 4*(R.risk:ℝ) < p.slack
  test : Axis.tested bed d (1-p.afterReport hold) R.t R.e
  certify : ∀ x : Axis.Cell → ℝ,
    (∀ i, |x i-Axis.truth bed d R.t R.h i| ≤ R.r) →
    Axis.intervals bed d R.t R.h R.r R.e x
  derivative : ∀ C, Anchor.upright C → ∀ y : Anchor.Query → ℚ,
    (∀ i, |(y i:ℝ)-Anchor.intact C (Anchor.perturb R.signStep i)| ≤ R.gap) →
    |(Anchor.reading y R.signStep:ℝ)-deriv (Anchor.margin C) 0| ≤ R.tolerance ∧
    R.tolerance < Anchor.reading y R.signStep

def fits (R : Design) (δ : ℝ) (n : ℕ) :=
  0 < R.digits ∧ 0 < R.anchorDigits ∧ 0 < R.trialDigits ∧
  1/(R.digits:ℝ)+radius δ n < R.r/2 ∧
  1/(R.anchorDigits:ℝ)+radius δ n < R.gap/2 ∧
  1/(R.trialDigits:ℝ)+radius δ n < R.risk/2

theorem certificate (z : ℚ) (hd : d ∈ Ioo (0:ℝ) 1) (hp : p.passes)
    (hu : Trial.Admissible p) (ha : δ ∈ Ioc (0:ℝ) 1) :
    ∃ R : Design, R.z = z ∧ Test R d p ∧ ∀ᶠ n : ℕ in atTop, fits R δ n := by
  obtain ⟨s,a,b,hs,ha',hb,hb',hy⟩ := Anchor.positive_design
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn (show (0:ℝ) < p.slack/4 from
    div_pos (Trial.slack_pos hp) (by norm_num))
  obtain ⟨t,e,ht,he,htest⟩ := Axis.finite (n:=2000) le_rfl hd
    (sub_pos.mpr (Trial.conditional hu hold).2)
  obtain ⟨h,r,hh,hr,hint⟩ := Axis.design bed (show 0 < (t:ℝ) by exact_mod_cast ht)
    (show 0 < (e:ℝ) by exact_mod_cast he)
  obtain ⟨k,hk,hk'⟩ := Axis.accuracy (half_pos (show (0:ℝ) < r by exact_mod_cast hr)) ha
  obtain ⟨v,hv,hv'⟩ := Axis.accuracy (half_pos (show (0:ℝ) < b by exact_mod_cast hb)) ha
  obtain ⟨q,hq,hq'⟩ := Axis.accuracy (half_pos hc) ha
  let R : Design := ⟨2000,z,t,e,h,r,k,s,a,b,v,c,q⟩
  refine ⟨R,rfl,⟨rfl,ht,⟨he,hh,by exact_mod_cast hr⟩,⟨hs,ha',hb,hb'⟩,
    ⟨by exact_mod_cast hc,show 4*(c:ℝ) < _ by linarith⟩,htest,hint d ⟨hd.1.le,hd.2.le⟩,hy⟩,?_⟩
  filter_upwards [hk',hv',hq'] with n h₁ h₂ h₃
  exact ⟨hk,hv,hq,h₁,h₂,h₃⟩

def centered (R : Design) (d : ℝ) (p : Trial) (y : Board) :=
  (∀ i, |(y.j i:ℝ)-Axis.truth bed d R.t R.h i| ≤ R.r) ∧
  (∀ i, |(y.v i:ℝ)-Anchor.intact (Real.exp (-(d*2))) (Anchor.perturb R.signStep i)| ≤ R.gap) ∧
  (∀ i, |(y.u i:ℝ)-p.afterReport i| ≤ R.risk)

theorem operate (h : Test R d p) (hp : p.passes) (hu : Trial.Admissible p)
    (hc : Anchor.upright (Real.exp (-(d*2)))) (hy : centered R d p y) :
    ready R y ∧ select R y = some combined ∧ control R y = (0,R.z) := by
  obtain ⟨_,hk⟩ := h.derivative _ hc y.v hy.2.1
  have ha₁ : |(y.v mean:ℝ)-Anchor.intact _ 0| ≤ R.gap := hy.2.1 mean
  have ha₂ : |(y.v confirm:ℝ)-Anchor.intact _ 0| ≤ R.gap := hy.2.1 confirm
  have hm := Anchor.basal hc
  have a : Anchor.allowed y.v R.signStep R.tolerance R.gap := by
    refine ⟨?_,?_,hk⟩
    · exact_mod_cast (show 0 < (y.v mean:ℝ)-R.gap by
        linarith [(abs_le.mp ha₁).1,h.focus.2.2.2])
    apply (Rat.cast_lt (K:=ℝ)).mp
    push_cast
    linarith [(abs_le.mp ha₂).1,h.focus.2.2.2]
  obtain ⟨fr,hf⟩ := Trial.computed hp h.accuracy.2.le y.u hy.2.2 hu
  obtain ⟨fa,fw⟩ := Axis.certifies bed h.units.1 hf h.test (h.certify _ hy.1)
  have he : R.active = bed.W := h.active
  have hr : ready R y := ⟨a,by rw [he];exact fa⟩
  refine ⟨hr,Trial.selected (paid:=fun i => i = combined → ready R y) hp
    (fun _ => hr) fr,?_⟩
  unfold control
  rw [he];exact fw R.z

end Integrated
end RenewableSelfRevision.Commit
