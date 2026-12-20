import RenewableSelfRevision.WitnessAudit.Uniform
noncomputable section
namespace RenewableSelfRevision.WitnessAudit.Joint
open MeasureTheory Ambient
open scoped ENNReal Fin.CommRing Fin.NatCast
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q p a : ℝ} {μ : Measure X} {Y : Ω → X} {H : Ω → ℝ} {ν : X → Measure Ω}

abbrev Test (X : Type*) := ℕ → Phase → X → ℝ≥0∞
def Check (f : Test X) := ∀ n i, Measurable (f n i)
def total (q : ℝ) (μ : Measure X) (f : Test X) :=
  ∑' n, atom q n * ∫⁻ x, ∑' i, f n i x ∂μ
def sum (q p a : ℝ) (f : Test X) (n : ℕ) (i : Phase) (x : X) :=
  ∑' j, transition q p n j *
    ∑' k, atom a k * f j (i+(k:Phase)) x

def apply (q p : ℝ) (Y : Ω → X) (H : Ω → ℝ) (ν : X → Measure Ω) (f : Test X) : Test X :=
  fun n i x => ∫⁻ w, sum q p (H w) f n i (Y w) ∂ν x

structure Driver (μ : Measure X) (ν : X → Measure Ω) (Y : Ω → X) (H : Ω → ℝ) : Prop where
  endp : Measurable Y
  rate : Measurable H
  pos : ∀ w, 0 < H w
  same : ∀ g : X → ℝ≥0∞, Measurable g →
    (∫⁻ x, ∫⁻ w, g (Y w) ∂ν x ∂μ) = ∫⁻ y, g y ∂μ
  support : ∀ g : X → ℝ≥0∞, Measurable g → ∀ x,
    (∫⁻ w, g (Y w) ∂ν x) = 0 ↔ (∫⁻ y, g y ∂μ) = 0

variable {f : Test X}

theorem atom_meas (k : ℕ) : Measurable (fun x => atom x k) := by
  unfold atom Predictor.poisson
  fun_prop

theorem Driver.test (h : Driver μ ν Y H) (hf : Check f) (n : ℕ) (i : Phase) :
    Measurable (fun w => sum q p (H w) f n i (Y w)) := by
  refine .ennreal_tsum fun j => measurable_const.mul (.ennreal_tsum fun k => ?_)
  exact ((atom_meas k).comp h.rate).mul ((hf _ _).comp h.endp)

omit [MeasurableSpace X] in
theorem rotate (ha : 0 ≤ a) (f : Test X) (n : ℕ) (x : X) :
    ∑' i, sum q p a f n i x = ∑' j, transition q p n j * ∑' i, f j i x := by
  unfold sum
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  rw [ENNReal.tsum_comm]
  have he (k : ℕ) : ∑' i : Phase, atom a k * f j (i+(k:Phase)) x =
      atom a k * ∑' i, f j i x := by
    rw [ENNReal.tsum_mul_left]
    exact congrArg (atom a k * ·) (Equiv.tsum_eq (Equiv.addRight (k:Phase)) (fun l => f j l x))
  simp_rw [he, ENNReal.tsum_mul_right,mass ha,one_mul]

theorem invariant (h : Driver μ ν Y H) (hf : Check f)
    (hq : 0 ≤ q) (hp : 0 ≤ p) (hu : p ≤ 1) :
    total q μ (apply q p Y H ν f) = total q μ f := by
  let g (j : ℕ) (x : X) := ∑' i, f j i x
  have hg (j : ℕ) : Measurable (g j) := .ennreal_tsum (hf j)
  have he (n : ℕ) : (∫⁻ x, ∑' i, apply q p Y H ν f n i x ∂μ) =
      ∑' j, transition q p n j * ∫⁻ y, g j y ∂μ := by
    have e (x : X) : ∑' i, apply q p Y H ν f n i x =
        ∫⁻ w, ∑' j, transition q p n j * g j (Y w) ∂ν x := by
      unfold apply
      rw [←lintegral_tsum (f:=fun i w => sum q p (H w) f n i (Y w))
        (fun i => (h.test hf n i).aemeasurable)]
      exact lintegral_congr fun w => rotate (h.pos w).le f n (Y w)
    have ht (j : ℕ) := (measurable_const (a:=transition q p n j)).mul (hg j)
    simp_rw [e]
    rw [h.same (fun y => ∑' j, transition q p n j * g j y) (.ennreal_tsum ht),
      lintegral_tsum (f:=fun j y => transition q p n j * g j y) (fun j => (ht j).aemeasurable)]
    exact tsum_congr fun j => lintegral_const_mul _ (hg j)
  unfold total
  simp_rw [he,←ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun j => ?_
  simp_rw [←mul_assoc,ENNReal.tsum_mul_right,Ambient.invariant hq hp hu,g]

end RenewableSelfRevision.WitnessAudit.Joint
