import RenewableSelfRevision.Reversal.Opposed

noncomputable section
namespace RenewableSelfRevision.Reversal.Opposed
open Real Filter Topology Perron Perron.Block Markov Markov.Law Sensitivity Transport
open scoped Classical
variable {r θ a : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1) (ht : 0 < θ)

def minimum (θ a : ℝ) := θ*a*tanh (a/2)
def R (θ a : ℝ) := store (P hr a) (work θ a) (minimum θ a)

theorem increments (θ a : ℝ) :
    let Q := (P hr a).eigen.law
    let Y := fun i x => ((R hr θ a).use i x ()).sum
    (∀ i x, Y i x = θ*a*(flag i x-tanh (a/2))) ∧
    Sensitivity.mean Y () Q = 0 ∧ covariance Y Y () Q = (θ*a)^2 / cosh (a/2)^2 := by
  intro Q Y
  have he (i : Unit) (x : Bool) : Y i x = work θ a i x - minimum θ a :=
    by simp [Y,R,store,sub_eq_add_neg]
  have hw := (measured (θ := θ) hr a)
  have hu := affine_law (Q := Q) (W := Y) (J := work θ a) () 1 (-minimum θ a) 0
    (by intro i x _; simp [he,sub_eq_add_neg])
  have hm : Sensitivity.mean (work θ a) () Q = minimum θ a := hw.1
  have hv : covariance (work θ a) (work θ a) () Q = (θ*a)^2 / cosh (a/2)^2 := hw.2
  exact ⟨fun i x => by rw [he,work,minimum,mul_sub],by simpa only [one_mul,one_pow,hm,
    add_neg_cancel,hv] using hu⟩

include ht in
theorem finite_ratio (ha : a ≠ 0) :
    (π^2 * ((θ*a)^2 / cosh (a/2)^2) / 8) / (θ * minimum θ a) =
      (π^2/4)*(a/sinh a) := by
  have hs : sinh a = 2*sinh (a/2)*cosh (a/2) := by
    rw [← sinh_two_mul]; ring_nf
  rw [minimum,tanh_eq_sinh_div_cosh,hs]
  have hu := sinh_ne_zero.mpr (show a/2 ≠ 0 by positivity)
  have hc := cosh_pos (a/2)
  field_simp
  ring

theorem strict (ha : a ≠ 0) :
    0 < a/sinh a ∧ a/sinh a < 1 := by
  rcases ha.lt_or_gt with h|h
  · have hs := sinh_neg_iff.mpr h
    exact ⟨div_pos_of_neg_of_neg h hs,(div_lt_iff_of_neg hs).mpr
      (by simpa using sinh_lt_self_iff.mpr h)⟩
  have hs := sinh_pos_iff.mpr h
  exact ⟨div_pos h hs,(div_lt_iff₀ hs).mpr (by simpa using self_lt_sinh_iff.mpr h)⟩

include ht in
theorem loss_limit (ha : a ≠ 0) :
    Tendsto (fun B => B^2 * log (r / factor (survival (P hr a) (R hr θ a) () B)) /
      (θ * minimum θ a)) atTop (𝓝 ((π^2/4)*(a/sinh a))) := by
  have hh : (P hr a).localMean (work θ a) () = minimum θ a := (measured hr a).1
  have hv : covariance (work θ a) (work θ a) () (P hr a).eigen.law =
      (θ*a)^2 / cosh (a/2)^2 := (measured hr a).2
  have he := (port_limit (P hr a) () (work θ a)
    (by rw [hv]; positivity)).div_const (θ*minimum θ a)
  rw [hv,hh,finite_ratio ht ha] at he
  unfold loss at he
  rw [root] at he
  exact he

include ht in
theorem purge_gap (ha : a ≠ 0) :
    ∃ (hf : 0 ≤ minimum θ a) (c : ℝ), 0 < c ∧ c < 1 ∧ ∀ B,
      factor (survival (P hr a) (purge (P hr a) (work θ a) (minimum θ a) hf) () B) / r ≤ c := by
  have hp : 0 < minimum θ a := by
    rw [minimum,tanh_eq_sinh_div_cosh]
    rcases ha.lt_or_gt with h|h
    · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg ht h)
        (div_neg_of_neg_of_pos (sinh_neg_iff.mpr (by linarith)) (cosh_pos _))
    exact mul_pos (mul_pos ht h) (div_pos (sinh_pos_iff.mpr (by linarith)) (cosh_pos _))
  have hh : ∃ x, minimum θ a < work θ a () x := by
    rcases ha.lt_or_gt with h|h
    · exact ⟨false,mul_lt_mul_of_neg_left (upper a).1 (mul_neg_of_pos_of_neg ht h)⟩
    exact ⟨true,mul_lt_mul_of_pos_left (upper a).2 (mul_pos ht h)⟩
  obtain ⟨x,hx⟩ := hh
  obtain ⟨c,hc,hc1,hg⟩ := gap_after_purge (P hr a) (work θ a) _ hp.le () true x
    (mul_pos hr.1 (positive _ _)) (mul_pos hr.1 (positive _ _)) hx
  rw [root] at hg
  exact ⟨hp.le,c,hc,hc1,fun B => hg B () _⟩

end RenewableSelfRevision.Reversal.Opposed
