import RenewableSelfRevision.Commissioning.Exchange
import RenewableSelfRevision.Commissioning.Catalyst
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset MeasureTheory RenewableSelfRevision.Predictor RenewableSelfRevision.Commit RenewableSelfRevision.Learning
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

def posterior (s : Bool) (R : Bool → d.Ω → Outcome.Path n) :=
  d.μ.real (d.cell s R true true)/d.denominator s R true

theorem reached (s b : Bool) (R : Bool → d.Ω → Outcome.Path n) :
    d.denominator s R b / 2 ∈ Icc (0.25:ℝ) 1 ∧ posterior d s R ∈ Icc (0.995:ℝ) 1 := by
  obtain ⟨hl,hu⟩ := (d.reach b s R).1
  obtain ⟨_,hp,hq⟩ := d.reach true s R
  have he : posterior d s R + d.μ.real (d.cell s R (!true) true)/d.denominator s R true = 1 := by
    rw [posterior,←add_div]
    exact div_self hp.ne'
  have hv : ε/(1-ε) ≤ 0.005 :=
    (div_le_iff₀ (by linarith [d.small.2])).mpr (by linarith [d.small.2])
  exact ⟨⟨by linarith [d.small.2],by linarith [d.small.2]⟩,by linarith,
    by linarith [div_nonneg (show 0 ≤ d.μ.real (d.cell s R (!true) true) from
      measureReal_nonneg) hp.le]⟩

variable {p a : ℝ}
def mix (hp : p ∈ Icc (0:ℝ) 1) (X Y : Device) : Device where
  S := X.S ⊕ Y.S
  outcomes := inferInstance
  p := Sum.elim (fun x => (1-p)*X.p x) (fun y => p*Y.p y)
  v := Sum.elim X.v Y.v
  ok := by
    refine ⟨?_,?_⟩
    · rintro (x|y)
      · exact mul_nonneg (sub_nonneg.mpr hp.2) (X.ok.nn x)
      exact mul_nonneg hp.1 (Y.ok.nn y)
    simp [Fintype.sum_sum_type,←mul_sum,X.ok.sum,Y.ok.sum]
  signed := by
    rintro (x|y)
    · exact X.signed x
    exact Y.signed y

theorem mix_read (hp : p ∈ Icc (0:ℝ) 1) (X Y : Device) :
    (mix hp X Y).value = Learning.blend p X.value Y.value := by
  simp [Device.value,mix,expectation,Fintype.sum_sum_type,mul_assoc,←mul_sum,Learning.blend]

def offered (ha : a ∈ Icc (0:ℝ) 1) (X : Device) : Arm where
  amount := {
    S := Option X.S
    outcomes := inferInstance
    p := fun z => Option.elim z (1-a) (fun x => a*X.p x)
    v := fun z => Option.elim z 0 X.v
    ok := by
      refine ⟨?_,?_⟩
      · rintro (_|x)
        · exact sub_nonneg.mpr ha.2
        exact mul_nonneg ha.1 (X.ok.nn x)
      simp [Fintype.sum_option,Option.elim,←mul_sum,X.ok.sum]
    signed := by
      rintro (_|x)
      · exact (abs_zero (α:=ℝ)).le.trans zero_le_one
      exact X.signed x
  }
  live := Option.isSome
  off := by rintro (_|x) <;>simp [Option.elim]

def targets (A : Arm) (x : ℝ) :=
  0.25 ≤ A.pulse.value ∧ A.amount.value / A.pulse.value = x

theorem given (ha : a ∈ Icc (0.25:ℝ) 1) (X : Device) :
    targets (offered (show a ∈ Icc (0:ℝ) 1 from ⟨by linarith [ha.1],ha.2⟩) X) X.value := by
  have hp : 0 < a := by linarith [ha.1]
  simp [targets,offered,Device.value,Arm.pulse,expectation,
    Fintype.sum_option,Option.elim,mul_assoc,←mul_sum,X.ok.sum,ha.1,hp.ne']

theorem after (s b : Bool) (R : Bool → d.Ω → Outcome.Path n) (X : Device) :
    ∃ B : Arm, targets B X.value ∧ B.pulse.value = d.denominator s R b/2 := by
  have ha := (reached d s b R).1
  refine ⟨_,given ha X,?_⟩
  simp [offered,Arm.pulse,Device.value,expectation,Fintype.sum_option,Option.elim,←mul_sum,X.ok.sum]

theorem post (s : Bool) (R : Bool → d.Ω → Outcome.Path n) (X Y : Device) :
    ∃ B : Arm, targets B (Learning.blend (posterior d s R) X.value Y.value) ∧
        B.pulse.value = d.denominator s R true/2 := by
  have hp := (reached d s true R).2
  rw [←mix_read (show posterior d s R ∈ Icc (0:ℝ) 1 from ⟨by linarith [hp.1],hp.2⟩)]
  exact after d s true R _

end RenewableSelfRevision.Commissioning
