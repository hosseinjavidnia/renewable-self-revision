import RenewableSelfRevision.Commissioning.Assay
noncomputable section
namespace RenewableSelfRevision.Commissioning
open Set Finset MeasureTheory RenewableSelfRevision.Predictor RenewableSelfRevision.Commit
open RenewableSelfRevision.Recovery RenewableSelfRevision.Recovery.Tape RenewableSelfRevision.Formation
open scoped Classical

variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

abbrev Shock := Bool → Bool → d.Ω → Outcome.Path n
abbrev Batch := Bool × d.Ω
def pmf (x : Batch d) := d.μ.real {x.2}/2
def flag (Z : Shock d) (s b : Bool) (x : Batch d) := decide (x.2 ∈ d.cell s (Z s) x.1 b)
def delivered (E : Bool → Set d.Ω) (x : Batch d) := decide (x.2 ∈ E x.1)
def seen (Z : Shock d) (s b : Bool) (E : Bool → Set d.Ω) (x : Batch d) : ℝ :=
  if flag d Z s b x && delivered d E x then 1 else 0

theorem normalized : Law (pmf d) := by
  refine ⟨fun _ => div_nonneg measureReal_nonneg (by norm_num),?_⟩
  simp [pmf,Fintype.sum_prod_type,←Finset.sum_div]

theorem atom (E : Set d.Ω) :
    (∑ x : d.Ω, if x ∈ E then d.μ.real {x} else 0) = d.μ.real E := by
  rw [←sum_filter,sum_measureReal_singleton]
  congr 1
  ext
  simp

theorem joint (Z : Shock d) (s b : Bool) (E : Bool → Set d.Ω) :
    expectation (pmf d) (seen d Z s b E) =
      (d.μ.real (d.cell s (Z s) b b ∩ E b)+d.μ.real (d.cell s (Z s) (!b) b ∩ E (!b)))/2 := by
  have he (v : Bool) :
      ∑ w : d.Ω, pmf d (v,w)*seen d Z s b E (v,w) =
        d.μ.real (d.cell s (Z s) v b ∩ E v)/2 := by
    rw [←atom,Finset.sum_div]
    apply sum_congr rfl
    intro w _
    by_cases hw : w ∈ d.cell s (Z s) v b ∩ E v
    · simp [pmf,seen,flag,delivered,hw,hw.1,hw.2]
    have hn := not_and.mp (show ¬(w ∈ d.cell s (Z s) v b ∧ w ∈ E v) from hw)
    by_cases h : w ∈ d.cell s (Z s) v b
    · simp [seen,flag,delivered,hw,h,hn h]
    simp [seen,flag,hw,h]
  rw [expectation,Fintype.sum_prod_type,Fintype.sum_bool,he,he]
  cases b <;>simp <;>ring

def record (Z : Shock d) (s b : Bool) (v : Batch d → ℝ) (hv : ∀ x, |v x| ≤ 1) : Arm where
  amount := ⟨Batch d,inferInstance,pmf d,fun x => if flag d Z s b x then v x else 0,
    normalized d,fun x => by dsimp only;split;exact hv x;norm_num⟩
  live := flag d Z s b
  off := by intro x h;simp [h]

theorem pulse (Z : Shock d) (s b : Bool) (v : Batch d → ℝ) (hv : ∀ x, |v x| ≤ 1) :
    (record d Z s b v hv).pulse.value = d.denominator s (Z s) b/2 := by
  have hh := joint d Z s b (fun _ => Set.univ)
  simp only [expectation,seen,delivered,Set.mem_univ,decide_true,Bool.and_true,Set.inter_univ] at hh
  exact hh

def score (Z : Shock d) (s b : Bool) (E : Bool → Set d.Ω) : Arm :=
  record d Z s b (fun x => if delivered d E x then 1 else 0) (by intro x;dsimp only;split <;>norm_num)

theorem score_law (Z : Shock d) (s b : Bool) (E : Bool → Set d.Ω) :
    targets (score d Z s b E) (d.score s (Z s) b E) := by
  have he : (score d Z s b E).amount.value = expectation (pmf d) (seen d Z s b E) := by
    unfold score record Device.value expectation
    apply sum_congr rfl
    intro x _
    simp [seen,ite_and]
  rw [targets,he,joint,score,pulse]
  refine ⟨(reached d s b (Z s)).1.1,?_⟩
  rw [Desk.score]
  ring

end RenewableSelfRevision.Commissioning
