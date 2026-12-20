import RenewableSelfRevision.Sensitivity.Hessian

noncomputable section
namespace RenewableSelfRevision.Reversal
open Real Finset Filter Topology Perron Perron.Block Joint
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]

abbrev EdgeSpace (S A : Type*) := EuclideanSpace ℝ (S × A)
def edge (i : S) (x : A) : EdgeSpace S A := EuclideanSpace.single (i,x) 1

omit [Nonempty S] in
def encode (J : S → A → ℝ) : Price (EdgeSpace S A) :=
  ∑ e : S × A, J e.1 e.2 • EuclideanSpace.proj e

omit [Nonempty S] in
@[simp] theorem encode_apply (J : S → A → ℝ) (i : S) (x : A) :
    encode J (edge i x) = J i x := by
  simp [encode,edge,ContinuousLinearMap.sum_apply,EuclideanSpace.single_apply]

omit [Nonempty S] in
@[simp] theorem decode (J : S → A → ℝ) : markPrice edge (encode J) = J := by
  funext i x
  exact encode_apply J i x

structure Fixed (P : ℝ → Block S A) : Prop where
  analytic : ∀ i x, AnalyticAt ℝ (fun a => (P a).p i x) 0
  same : ∀ᶠ a in 𝓝 0, (P a).dest = (P 0).dest ∧
    ∀ i x, 0 < (P a).p i x ↔ 0 < (P 0).p i x

variable (P : ℝ → Block S A) (J : S → A → ℝ)

def shift (a : ℝ) (i : S) (x : A) :=
  if 0 < (P 0).p i x then log ((P a).p i x) - log ((P 0).p i x) else 0

def rates (a : ℝ) := encode (shift P a)
def weight (s : ℝ × ℝ) := rates P s.1 + s.2 • encode J
def pressure (s : ℝ × ℝ) := (P s.1).pressure J s.2

omit [Fintype S] [Nonempty S] in
theorem ext {M N : Block S A} (hd : M.dest = N.dest) (hp : M.p = N.p) :
    M = N := by
  cases M; cases N; cases hd; cases hp; rfl

namespace Fixed
variable {P} (h : Fixed P)
include h

omit [Nonempty S] in
theorem rates_analytic : AnalyticAt ℝ (rates P) 0 := by
  apply Finset.analyticAt_fun_sum
  intro e _
  refine AnalyticAt.smul (f := fun z => shift P z e.1 e.2)
    (g := fun _ => EuclideanSpace.proj e) ?_ analyticAt_const
  by_cases hp : 0 < (P 0).p e.1 e.2
  · simp only [shift,if_pos hp]
    exact ((h.analytic _ _).log hp).sub analyticAt_const
  simp only [shift,if_neg hp]
  exact analyticAt_const

omit [Nonempty S] in
theorem represent : ∀ᶠ a in 𝓝 0, biased (P 0) edge (rates P a) = P a := by
  filter_upwards [h.same] with a ha
  refine ext ?_ ?_
  · exact ha.1.symm
  funext i x
  simp only [biased,tilt,rates,encode_apply,one_mul,shift]
  by_cases hp : 0 < (P 0).p i x
  · rw [if_pos hp,exp_sub,exp_log ((ha.2 _ _).mpr hp),exp_log hp,mul_div_cancel₀ _ hp.ne']
  have hz := le_antisymm (le_of_not_gt hp) ((P 0).nn i x)
  have hz' := le_antisymm (le_of_not_gt (mt (ha.2 i x).mp hp)) ((P a).nn i x)
  simp [hz,hz']

theorem analytic_joint : AnalyticAt ℝ (pressure P J) 0 := by
  have hf : AnalyticAt ℝ (fun s : ℝ × ℝ => s.1) 0 := (ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt (0 : ℝ × ℝ)
  have hg : AnalyticAt ℝ (fun s : ℝ × ℝ => s.2) 0 := (ContinuousLinearMap.snd ℝ ℝ ℝ).analyticAt (0 : ℝ × ℝ)
  have hw : AnalyticAt ℝ (weight P J) 0 :=
    (h.rates_analytic.comp' (f := fun s : ℝ × ℝ => s.1) (x := 0) hf).add (hg.smul (g := fun _ => encode J) analyticAt_const)
  refine ((price_analytic (P 0) edge (weight P J 0)).comp' hw).congr ?_
  filter_upwards [hf.continuousAt.eventually h.represent] with s hs
  rw [weight,price_shift,hs,decode]
  rfl

end Fixed
end RenewableSelfRevision.Reversal
