import RenewableSelfRevision.Paired.Calibration
import RenewableSelfRevision.Paired.Conditioning
import RenewableSelfRevision.Markov.Corrected
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The population experiments as one-state laws. A letter records both
the offer and, for the four-offer process, an independent flip. The two
store coordinates are indexed by true (left) and false (right), as in
the triangular readiness region. The third coordinate is the centered mark. -/
noncomputable section
namespace RenewableSelfRevision.Paired
open Triangle Markov

private def flipMass (z : Bool) : ℝ := if z then 1/16 else 3/16

private theorem average_four (f : Act × Bool → ℝ) :
    (∑ x : Act × Bool, flipMass x.2 * f x) = meanFour f := by
  rw [Fintype.sum_prod_type]
  change (∑ a ∈ alphabet, ∑ z : Bool, flipMass z * f (a,z)) = _
  simp [alphabet, flipMass, meanFour, flipMean]
  ring

private theorem average_six (f : JointOffer → ℝ) :
    (∑ x : JointOffer, 1/6 * f x) = meanSix f := by
  change (∑ x ∈ ({.takeL,.takeR,.takeBoth,.addL,.addR,.addBoth} : Finset JointOffer),
    1/6 * f x) = _
  simp [meanSix]
  ring

def fourLaw : Law Unit (Act × Bool) where
  dest _ _ := ()
  p _ a := flipMass a.2
  nn _ _ := by unfold flipMass; split <;> norm_num
  total _ := by
    have h := average_four (fun _ => 1)
    norm_num [meanFour, flipMean] at h
    exact h
  reach i j := by cases i; cases j; exact Relation.ReflTransGen.refl

def sixLaw : Law Unit JointOffer where
  dest _ _ := ()
  p _ _ := 1/6
  nn _ _ := by norm_num
  total _ := by simp [offer_counts.2]
  reach i j := by cases i; cases j; exact Relation.ReflTransGen.refl

structure Design where
  Letter : Type
  [alphabet : Fintype Letter]
  law : Law Unit Letter
  debit : Letter → ℝ × ℝ
  revision : Letter → ℝ

attribute [scoped instance] Design.alphabet

def design : Rule → Design
  | .A => ⟨Act × Bool, fourLaw, markedDebit, fun x => fourRevision false x.1⟩
  | .B => ⟨Act × Bool, fourLaw, markedDebit, fun x => fourRevision true x.1⟩
  | .C => ⟨Act × Bool, fourLaw, markedDebit, fun x => noisyRevision x.1 x.2⟩
  | .D => ⟨JointOffer, sixLaw, jointDebit, jointRevision false⟩
  | .E => ⟨JointOffer, sixLaw, jointDebit, jointRevision true⟩

abbrev Signal := EuclideanSpace ℝ (Option Bool)

def store (i : Bool) : Signal →L[ℝ] ℝ := EuclideanSpace.proj (some i)
def revision : Signal →L[ℝ] ℝ := EuclideanSpace.proj none

def Design.signal (d : Design) (_ : Unit) (a : d.Letter) : Signal :=
  WithLp.toLp 2 fun i => match i with
    | some true => (d.debit a).1
    | some false => (d.debit a).2
    | none => d.revision a - 1/2

def Design.avg (d : Design) := weightedMean (d.law.p ())

private theorem avg_four : weightedMean (fourLaw.p ()) = meanFour :=
  funext average_four

private theorem avg_six : weightedMean (sixLaw.p ()) = meanSix :=
  funext average_six

theorem law_moments (r : Rule) :
    moments (design r).avg (design r).debit (design r).revision = population r := by
  cases r <;> simp only [design, Design.avg, avg_four, avg_six, population]

theorem law_means (r : Rule) :
    (design r).avg (fun a => ((design r).debit a).1) = 0 ∧
    (design r).avg (fun a => ((design r).debit a).2) = 0 ∧
    (design r).avg (design r).revision = 1/2 := by
  obtain ⟨l,r',s,t⟩ := centered_debits
  obtain ⟨ab,c,de⟩ := half_rate
  cases r <;> simp only [design, Design.avg, avg_four, avg_six, l, r', s, t, ab, c, de, and_self]

theorem centered (r : Rule) :
    (design r).law.center () ((design r).law.row (design r).signal) = 0 := by
  let d := design r
  have hw : d.law.weight () () = 1 := by simpa using d.law.weight_sum ()
  rw [Law.center, Fintype.sum_unique]
  change d.law.weight () () • d.law.row d.signal () = _
  rw [hw, one_smul, Law.row]
  obtain ⟨hx,hy,hj⟩ := law_means r
  ext i
  change (EuclideanSpace.proj i : Signal →L[ℝ] ℝ) (∑ a, d.law.p () a • d.signal () a) = 0
  simp only [map_sum, map_smul, smul_eq_mul]
  match i with
  | some true => exact hx
  | some false => exact hy
  | none =>
    change (∑ a, d.law.p () a * (d.revision a - 1/2)) = 0
    rw [show (∑ a, d.law.p () a * (d.revision a - 1/2)) =
        d.avg d.revision - 1/2 by
          simp only [Design.avg, weightedMean, mul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_mul, d.law.total, one_mul]]
    exact sub_eq_zero.mpr hj

def fitted (w : ℝ × ℝ) : Signal →L[ℝ] ℝ := w.1 • store true + w.2 • store false

/-- The residual is orthogonal to both resource coordinates
in the following sense: the centered mark and its fit have the same
covariance with each of the two debits. -/
theorem fitted_covariance (r : Rule) (i : Bool) :
    let d := design r
    d.avg (fun a => revision (d.signal () a) * store i (d.signal () a)) =
    d.avg (fun a => fitted (weights r) (d.signal () a) * store i (d.signal () a)) := by
  let d := design r
  let x := fun a => (d.debit a).1
  let y := fun a => (d.debit a).2
  obtain ⟨hx,hy,_⟩ := law_means r
  have h := (weights_solve r).2
  rw [← law_moments] at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  simp only [moments, covariance, hx, hy, zero_mul, sub_zero] at h₁ h₂
  have eq (z : d.Letter → ℝ) (hz : d.avg z = 0)
      (hs : d.avg (fun a => x a * z a) * (weights r).1 +
        d.avg (fun a => y a * z a) * (weights r).2 = d.avg (fun a => d.revision a * z a)) :
      d.avg (fun a => revision (d.signal () a) * z a) =
        d.avg (fun a => fitted (weights r) (d.signal () a) * z a) := by
    have h' : d.avg (fun a => d.revision a * z a) - d.avg z / 2 =
        d.avg (fun a => x a * z a) * (weights r).1 +
        d.avg (fun a => y a * z a) * (weights r).2 := by rw [hz, zero_div, sub_zero, hs]
    change d.avg (fun a => (d.revision a - 1/2) * z a) =
      d.avg (fun a => ((weights r).1 * x a + (weights r).2 * y a) * z a)
    simp only [Design.avg, weightedMean, div_eq_mul_inv, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at h' ⊢
    convert h' using 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  cases i
  · apply eq y hy
    simpa only [x, y, d, mul_comm] using h₂
  · apply eq x hx
    simpa only [x, y, d, mul_comm] using h₁

end RenewableSelfRevision.Paired
