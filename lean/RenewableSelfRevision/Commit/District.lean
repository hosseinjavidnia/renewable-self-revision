import RenewableSelfRevision.Commit.Shift
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open Act RenewableSelfRevision.Predictor
namespace Integrated
variable {R : Design} {D : Instruments} {n : ℕ} {δ : ℝ} {y : Board}

open RenewableSelfRevision.Latches NormedSpace
namespace Wind

variable {k d : ℝ} {x : Rates}

def matchesRates (D : Instruments) (R : Design) (x : Rates) :=
  (∀ i, (D.axis i).value = probe bed x R.t R.h i) ∧
  (∀ i, (D.focus i).value = guard x (Anchor.perturb R.signStep i)) ∧
  (∀ i, (D.challenge i).value = (primary R.z x).afterReport i)

theorem realize (hz : 0 < R.z) (h : Test R d (primary R.z (center k d)))
    (hl : localLaw R k d x) :
    ∃ D : Instruments, matchesRates D R x ∧ (∀ i, (D.axis i).S = bed.State) ∧
      (∀ i, (D.focus i).S = Bool) ∧ (∀ i, (D.challenge i).S = Bool) := by
  obtain ⟨hlv,h₂,h₃,_⟩ := hl
  obtain ⟨e,he⟩ := Classical.axiomOfChoice (β:=fun _ : Axis.Cell => Device)
    (r:=fun i a => a.S = bed.State ∧ a.value = probe bed x R.t R.h i)
    (cell bed hlv h₂ h₃ (by exact_mod_cast h.forecast) h.units.2.1)
  have hh := h.focus.1
  have ha (i : Anchor.Query) : guard x (Anchor.perturb R.signStep i) ∈ Icc (0:ℝ) 1 := by
    have hr : -(1/2:ℝ) ≤ Anchor.perturb R.signStep i := by
      cases i <;>simp [Anchor.perturb] <;>linarith [hh.1,hh.2]
    exact Ioo_subset_Icc_self (Trial.dot (Trial.laplace
      (show 0 ≤ x 5*2 by linarith [hlv 5]))
      (repair_range (by linarith) (hlv 4).le (by norm_num)))
  have ht := Trial.admissible (hlv 0) (hlv 1) (hlv 2) (hlv 3) (hlv 4) (hlv 5)
    (show (0:ℝ) < R.z by exact_mod_cast hz)
  let a := fun i => Trial.flip _ (ha i)
  exact ⟨⟨e,a,Trial.test ht⟩,⟨fun i => (he i).2,fun i => Trial.hit _ (ha i),
    fun i => Trial.hit _ (Ioo_subset_Icc_self (Trial.conditional ht i))⟩,fun i => (he i).1,fun _ => rfl,fun _ => rfl⟩

theorem read (hl : localLaw R k d x) (hD : matchesRates D R x)
    (hf : fits R δ n) (w : Records D n) (hw : eligible δ w) :
    centered R d (primary R.z (center k d)) (observe R w) := by
  obtain ⟨_,_,_,_,hj,hv,hu⟩ := hl
  obtain ⟨h₁,h₂,h₃,ha,hb,hc⟩ := hf
  have ht {r a b c : ℝ} (h : |a-b| < r/2) (h' : |b-c| < r/2) : |a-c| ≤ r :=
    (abs_sub_le _ b _).trans (by linarith)
  refine ⟨fun i => ht ?_ (hj i),fun i => ht ?_ (hv i),fun i => ht ?_ (hu i)⟩
  · rw [← hD.1];exact (Axis.stored _ h₁ _ hw.1 _).trans_lt ha
  · rw [← hD.2.1];exact (Axis.stored _ h₂ _ hw.2.1 _).trans_lt hb
  rw [← hD.2.2];exact (Axis.stored _ h₃ _ hw.2.2 _).trans_lt hc

theorem execute (hl : localLaw R k d x) (hD : matchesRates D R x)
    (hz : R.z ∈ Ioc (0:ℚ) 1) (h : Test R d (primary R.z (center k d)))
    (hp : (primary R.z (center k d)).passes) (hu : Trial.Admissible (primary R.z (center k d)))
    (hc : Anchor.upright (Real.exp (-(d*2)))) (ha : δ ∈ Ioc (0:ℝ) 1) (hm : 27*δ < 1)
    (hn : 0 < n) (hf : fits R δ n) :
    exercised R D δ n ∧ Installed (x 0) (x 5) (primary R.z x) R D δ n := by
  have hi : exercised R D δ n := fun w hw => operate h hp hu hc (read hl hD hf w hw)
  obtain ⟨w,hw,hw'⟩ := support D ha hm hn
  obtain ⟨h₀,h₁,h₂⟩ := hi w hw
  obtain ⟨hl',hw,hv,_,_,_,hf',ht⟩ := strict_gain h₀ h.units.1 hz
  have hlv := hl.1
  have hp' := Trial.admissible (hlv 0) (hlv 1) (hlv 2) (hlv 3) (hlv 4) (hlv 5)
    (show (0:ℝ) < R.z by exact_mod_cast hz.1)
  refine ⟨hi,w,supported (hlv 0) (hlv 5) hp' _ _ hw',by assumption,h₀,h₁,h₂,hv.symm,hl',
    hw,hf',ht,?_,fun c => (financed _ _ _ c).2.2.1⟩
  intro i
  rw [access,Trial.common _ (Trial.access_range 10 (hlv 0) (hlv 5)).1]
  exact hD.2.2 i

end Wind
end Integrated
end RenewableSelfRevision.Commit
