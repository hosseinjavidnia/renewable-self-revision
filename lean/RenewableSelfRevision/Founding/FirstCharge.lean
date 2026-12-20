import RenewableSelfRevision.Founding.Adhesion
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open RenewableSelfRevision.Predictor Finset

/-- A separate funded support circuit has positive failure intensity.
It is held across all potential startup frames for time T, including
unsuccessful draws. The fitted table and accepted record come from
the two distinct calibration banks. -/
def lossCell (s : Bool) (l : ℕ) (g : Pace.Setup n ε α τ) (f : Initial.Fixture g)
    (k : ℕ) (T β : ℝ) (x : d.Cache) :=
  let v := d.applicant s l x
  let a := (f.bank i k).prob.real (f.credit i k)
  v*(1-a)+v*a*(1-exp (-(β*T)))

theorem supports (s : Bool) (l : ℕ) (g : Pace.Setup n ε α τ) (f : Initial.Fixture g)
    {k : ℕ} (hk : 0 < k) (hw : radius α k < f.threshold)
    {T β : ℝ} (ht : 0 < T) (hr : 0 < β) (h0 : β*T < 0.001) :
    let a := (f.bank i k).prob.real (f.credit i k)
    let L := d.lossCell s l g f k T β
    d.Support s l L ∧ ∀ x, d.startRow s l L x = d.applicant s l x*a*exp (-(β*T)) := by
  intro a L
  let lost := fun x => d.applicant s l x*a*(1-exp (-(β*T)))
  have hp : 0 ≤ a := measureReal_nonneg
  have he : a ≤ 1 := measureReal_le_one
  have hj : 0 ≤ 1-exp (-(β*T)) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos hr ht).le))
  have hl (x) : lost x ∈ Icc 0 (d.applicant s l x*a) :=
    ⟨mul_nonneg (mul_nonneg measureReal_nonneg hp) hj,
      mul_le_of_le_one_right (mul_nonneg measureReal_nonneg hp) (by linarith [exp_pos (-(β*T))])⟩
  have hu : ∑ x, lost x ≤ 0.001 := by
    have hh : (d.slate s l).real univ ≤ 1 := by
      simpa [measureReal_def] using ENNReal.toReal_mono (by finiteness) (d.slate_bounds s l).1
    unfold lost
    rw [←sum_mul,←sum_mul,d.applicants]
    exact (mul_le_of_le_one_left hj (mul_le_one₀ hh hp he)).trans
      (by linarith [add_one_le_exp (-(β*T))])
  obtain ⟨ha,hb⟩ := d.backed f hk hw lost hl hu
  refine ⟨ha,fun x => ?_⟩
  exact (hb x).trans (by unfold lost a;ring)

theorem power_ready (s : Bool) {l : ℕ} (hl : (0.51:ℝ)^l < 0.001)
    (g : Pace.Setup n ε α τ) (f : Initial.Fixture g)
    {k : ℕ} (hk : 0 < k) (hw : radius α k < f.threshold)
    {T : ℝ} (ht : 0 < T) {γ : ℝ} (hγ : γ ∈ Ioc (0:ℝ) 1) :
    ∃ β > (0:ℝ), β*T < 0.001 ∧
      let loss := d.lossCell s l g f k T β
      0.995 < d.entrant s l loss ∧
      ∀ F ∈ Ioc (0:ℝ) 1, d.Ready F γ s l loss := by
  let β := 0.0005/T
  have hh : 0 < β := by unfold β; positivity
  have hu : β*T < 0.001 := by unfold β; rw [div_mul_cancel₀ _ ht.ne'];norm_num
  have he := (d.supports s l g f hk hw ht hh hu).1
  exact ⟨β,hh,hu,(d.start_bounds hl he).1.1,fun _ h => ⟨h,hγ,hl,he⟩⟩

end RenewableSelfRevision.Recovery.Tape.Desk

