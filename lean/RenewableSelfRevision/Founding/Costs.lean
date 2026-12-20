import RenewableSelfRevision.Founding.Applicants
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open RenewableSelfRevision.Commit RenewableSelfRevision.Predictor
variable {s : Bool} {l : ℕ}

def applicant (s : Bool) (l : ℕ) (x : d.Cache) := (d.slate s l).real {x}

theorem applicants (s : Bool) (l : ℕ) :
    ∑ x, d.applicant s l x = (d.slate s l).real univ := by
  letI : IsFiniteMeasure (d.slate s l) := ⟨lt_of_le_of_lt (d.slate_bounds s l).1
    (by finiteness)⟩
  have hd : Pairwise (Function.onFun Disjoint (fun x : d.Cache => ({x} : Set d.Cache))) :=
    fun _ _ h => Set.disjoint_singleton.mpr h
  unfold applicant
  rw [←measureReal_iUnion_fintype hd (fun _ => measurableSet_singleton _)]
  congr 1; ext x; simp

theorem comes_from {x : d.Cache} (h : 0 < d.applicant s l x) :
    ∃ (w : d.Ω) (h : w ∈ d.steady true), x = d.login s (d.records h) := by
  have hp : 0 < d.slate s l {x} := pos_of_ne_zero (fun he => by
    simp [applicant,measureReal_def,he] at h)
  apply d.origin
  by_contra! hz
  have h0 := nonpos_iff_eq_zero.mp hz
  suffices hh : ∀ m : ℕ, d.slate s m {x} = 0 by simp [hh] at hp
  intro m
  induction m with
  | zero => simp [slate]
  | succ m ih => simp [slate,h0,ih]

/-- At each retained record debit the probability of losing the
founder's support or the independent test of the stationary table.
Losses may be concentrated on particular records. -/
def startRow (s : Bool) (l : ℕ) (loss : d.Cache → ℝ) (x : d.Cache) :=
  d.applicant s l x - loss x

structure Support (s : Bool) (l : ℕ) (loss : d.Cache → ℝ) : Prop where
  live : ∀ x, loss x ∈ Icc 0 (d.applicant s l x)
  risk : ∑ x, loss x ≤ 0.001 + 5*α

variable {loss : d.Cache → ℝ}

theorem start_bounds (hl : (0.51:ℝ)^l < 0.001) (h : d.Support s l loss) :
    (∑ x, d.startRow s l loss x) ∈ Ioc (0.995:ℝ) 1 ∧
    ∀ x, d.startRow s l loss x ∈ Icc 0 (d.applicant s l x) := by
  have hh := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.5)
    (by norm_num : (0.5:ℝ) ≤ 0.51) l).trans hl.le
  have hu : (d.slate s l).real univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono (by finiteness) (d.slate_bounds s l).1
  unfold startRow
  rw [Finset.sum_sub_distrib,d.applicants]
  have hw : 0 ≤ ∑ x, loss x := Finset.sum_nonneg fun x _ => (h.live x).1
  exact ⟨⟨by linarith [(d.slate_bounds s l).2,h.risk,d.small.2,d.share.2],by linarith⟩,
    fun x => ⟨sub_nonneg.mpr (h.live x).2,sub_le_self _ (h.live x).1⟩⟩

/-- On a separate calibration bank the certified admission cell is
independent of the applicant draws. The additional physical outage can
be correlated with those samples or with the covered entry record. -/
theorem backed {h : Pace.Setup n ε α τ} (g : Initial.Fixture h)
    {k : ℕ} (hk : 0 < k) (hw : radius α k < g.threshold)
    (lost : d.Cache → ℝ)
    (hL : ∀ x, lost x ∈ Icc 0
      (d.applicant s l x*(g.bank i k).prob.real (g.credit i k)))
    (hS : ∑ x, lost x ≤ 0.001) :
    let a := (g.bank i k).prob.real (g.credit i k)
    let L := fun x => d.applicant s l x*(1-a)+lost x
    d.Support s l L ∧ ∀ x, d.startRow s l L x = d.applicant s l x*a-lost x := by
  intro a L
  have hl := g.guaranteed i hk d.legal hw
  have ha : a ≤ 1 := measureReal_le_one
  have ht : (d.slate s l).real univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono (by finiteness) (d.slate_bounds s l).1
  refine ⟨⟨fun x => ?_,?_⟩,fun x => by unfold startRow L;ring⟩
  · have hb : 0 ≤ d.applicant s l x := measureReal_nonneg
    have hc : lost x ≤ d.applicant s l x*a := (hL x).2
    exact ⟨add_nonneg (mul_nonneg hb (sub_nonneg.mpr ha)) (hL x).1,by unfold L;linarith⟩
  · unfold L
    rw [Finset.sum_add_distrib,←Finset.sum_mul,d.applicants]
    have hc : 1-5*α ≤ a := hl
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr ha) ht]

end RenewableSelfRevision.Recovery.Tape.Desk

