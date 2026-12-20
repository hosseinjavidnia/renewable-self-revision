import RenewableSelfRevision.Reversal.Port

noncomputable section
namespace RenewableSelfRevision.Reversal.Asymmetric
open Real Finset Filter Topology Perron Perron.Block Markov Markov.Law Sensitivity Transport
open scoped Classical
variable {r s θ : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (hs : s ∈ Set.Ioc (0:ℝ) 1)
    (ht : 0 < θ)

def block : Block Unit Unit where
  dest _ _ := ()
  p _ _ := r
  nn _ _ := hr.1.le
  live _ := ⟨(),hr.1⟩
  reach _ _ := .refl

def work (r s θ : ℝ) (_ _ : Unit) := θ * log (r/s)

def calibration : Calibrated (block hr) (block hs) θ (work r s θ) where
  rev := Equiv.refl _
  support _ _ := iff_of_true hr.1 hs.1
  origin _ _ _ := rfl
  target _ _ _ := rfl
  positive := ht
  potential _ := 0
  ratio _ _ _ := by
    change log (r/s) = θ*log (r/s)/θ + 0 - 0
    rw [add_zero,sub_zero,mul_div_cancel_left₀ _ ht.ne']

theorem root : (block hr).eigen.root = r := by
  apply (mul_left_inj' ((block hr).eigen.positive ()).ne').mp
  rw [← (block hr).eigen.row,op_apply,Fintype.sum_unique]
  rfl

theorem deterministic (r s θ : ℝ) (M : Block Unit Unit) :
    M.localMean (work r s θ) () = θ*log (r/s) ∧
    covariance (work r s θ) (work r s θ) () M.eigen.law = 0 := by
  have he := measured (M := M) (W := work r s θ) (J := work r s θ)
    () 0 (θ*log (r/s)) 0 (fun _ _ _ => by simp [work])
  simpa using he

theorem tight : (calibration hr hs ht).toMatch.KL () = 0 := by
  have he := (calibration hr hs ht).feed ()
  rw [(deterministic _ _ _ _).1,root,root] at he
  exact (mul_right_inj' ht.ne').mp he |>.symm |> fun h => by linarith

include ht hs in
theorem extraction (hd : r < s) :
    let M := block hr
    let W := work r s θ
    let f := θ*log (r/s)
    f < 0 ∧ IsLeast {x | retains M () (store M W x)} f ∧
    IsLeast {x | 0 ≤ x ∧ retains M () (store M W x)} 0 ∧
    ∀ᶠ B in atTop, ∀ n, survival M (store M W f) () B n = ∑ w ∈ histories Unit n, M.weight () w := by
  intro M W f
  have hf : f < 0 := mul_neg_of_pos_of_neg ht (log_neg (div_pos hr.1 hs.1)
    ((div_lt_one hs.1).mpr hd))
  have hh : M.localMean W () = f := (deterministic _ _ _ _).1
  have hu := individual M () W
  rw [hh,max_eq_left hf.le] at hu
  exact ⟨hf,hu.1,hu.2,(label M () W f).flat hh.symm (deterministic _ _ _ _).2
    (fun _ hn => (hn (Subtype.ext rfl)).elim)⟩

/-- A fixed one-state table with equal forward and reverse masses
cannot calibrate a nonzero additional work charge. -/
theorem hidden_bill {W : Unit → Unit → ℝ} (C : Calibrated (block hr) (block hr) θ W) :
    W () () = 0 := by
  have hh := C.ratio () () hr.1
  change log (r/r) = W () ()/θ + C.potential () - C.potential () at hh
  rw [div_self hr.1.ne',log_one,add_sub_cancel_right] at hh
  exact (div_eq_zero_iff.mp hh.symm).resolve_right C.positive.ne'

end RenewableSelfRevision.Reversal.Asymmetric
