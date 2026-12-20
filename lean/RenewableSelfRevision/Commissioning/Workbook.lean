import RenewableSelfRevision.Commissioning.Tail
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset MeasureTheory RenewableSelfRevision.Predictor RenewableSelfRevision.Commit
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

def orientation (s b : Bool) :=
  match i with
  | .catalyst => jointSuccess d.panel (d.socket true) (d.socket false) s b
  | .exchange => 0

theorem polarity (s b : Bool) : orientation d s b ∈ Icc (0:ℝ) 1 := by
  cases i
  case exchange => exact ⟨le_rfl,zero_le_one⟩
  have hc : d.panel ∈ Icc (0:ℝ) 1 := ⟨by linarith [show (0.999:ℝ) < d.panel from d.panel_ok.1],
    d.panel_ok.2⟩
  have hj {j : ℝ} (hj : 3 ≤ j) : race j ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hl,hu⟩ := race_bounds hj
    have hh : 0 < j := by linarith
    exact ⟨(by positivity : 0 ≤ j/(j+1)*(1-0.00034)).trans hl.le,
      hu.le.trans ((div_le_one (by positivity)).mpr (by linarith))⟩
  have mul {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      x*y ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hx.1 hy.1,mul_le_one₀ hx.2 hy.1 hy.2⟩
  have add {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
      (x+y)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  simp only [orientation,jointSuccess,mul_div_assoc]
  apply mul (mul hc (hj (by norm_num)))
  split <;>exact add (mul (d.socket_ok true) (hj (by norm_num)))
    (mul (d.socket_ok false) (hj (by norm_num)))

variable {d} {Z : Shock d} (L : Tail d Z) (s : Bool) (B : Bool → Axis.Cell → ℝ)

def truth : Index → ℝ
  | .inl b => orientation d s b
  | .inr (v,.inl z) => B v z
  | .inr (v,.inr z) => L.mark v z

theorem located_at (hl : d.socket false = race 0.00045) : located i s (truth L s B) := by
  intro hi
  subst i
  refine ⟨d.panel,d.socket true,d.socket false,d.panel_ok.1,
    by linarith [d.productive,d.small.2],by rw [hl];exact Contact.low.2,fun b => ?_⟩
  simp [truth,orientation]
  norm_num

def possible (B : Bool → Axis.Cell → ℝ) :=
  ∀ s z, ∃ A : Arm, targets A (B s z) ∧ A.pulse.value = d.denominator s (Z s) true/2

def normal (d : Desk i n ε α τ) (Z : Shock d) : Index → ℝ
  | .inl _ => 1
  | .inr (v,.inl _) => d.denominator v (Z v) true/2
  | .inr (v,.inr z) => d.denominator v (Z v) z.1/2

theorem provision (hb : possible (d:=d) (Z:=Z) B) :
    ∃ A : Bank, (∀ z, targets (A z) (truth L s B z) ∧ (A z).pulse.value = normal d Z z) ∧
       ∀ r ≥ (0:ℝ), close A r (truth L s B) := by
  have hp (z) : ∃ A : Arm, targets A (truth L s B z) ∧ A.pulse.value = normal d Z z := by
    rcases z with b|⟨v,x|x⟩
    · have h := given (a:=1) (by constructor <;>norm_num) (Trial.flip _ (polarity d s b))
      rw [Trial.hit] at h
      refine ⟨_,h,?_⟩
      simp [normal,offered,Arm.pulse,Device.value,expectation,Fintype.sum_option,Option.elim,
        (Trial.flip _ (polarity d s b)).ok.sum]
    · exact hb _ _
    exact ⟨_,L.readout v x⟩
  choose A ha using hp
  refine ⟨A,ha,fun r hr z => ⟨(ha z).1.1,?_⟩⟩
  rw [(ha z).1.2,sub_self,abs_zero]
  positivity

end RenewableSelfRevision.Commissioning
