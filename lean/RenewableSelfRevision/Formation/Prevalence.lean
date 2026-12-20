import RenewableSelfRevision.Formation.SupplyShift
import RenewableSelfRevision.Formation.Dilution
import RenewableSelfRevision.Formation.Reward

open Real Set Finset Filter Topology
noncomputable section
namespace RenewableSelfRevision.Formation.Prevalence

variable {S : Type*} (g : Greedy S)

def gain (ξ : ℝ) := ξ^2*g.u^2*g.l*(g.l-g.b)
def occupied (i : S) (ξ q : ℝ) := ∑' n : ℕ, ξ^n*g.run q n true i

theorem increase {x y w v a d G M H c : ℝ}
    (hw : c ≤ w) (hc : 0 < c) (hv : 0 < v) (ha : 0 < a) (hd : 0 < d)
    (hx : x ∈ Icc (0:ℝ) M) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (h1 : d*G ≤ y-x) (h2 : v-w ≤ d*H) (h3 : M*H < c*G) :
    a*x/w < a*y/v := by
  rw [share (hc.trans_le hw) hv,mul_assoc,mul_assoc]
  apply mul_lt_mul_of_pos_left _ ha
  have he := mul_le_mul_of_nonneg_left h2 hx.1
  have hf := mul_le_mul_of_nonneg_right hx.2 (mul_nonneg hd.le hh)
  linarith [mul_lt_mul_of_pos_left h3 hd,mul_le_mul_of_nonneg_left hw (mul_nonneg hd.le hg),
    mul_le_mul_of_nonneg_left h1 (hc.trans_le hw).le]

/-- Every competing hardware choice stays in the denominator. The
constant d may include all nonproducing layouts and fixed clearance. -/
theorem dilute {z ξ C c d a : ℝ} (i : S) (hz : z ∈ Ico (0:ℝ) 1)
    (he : ξ ∈ Ico (0:ℝ) 1) (ha : 0 < a) (hc : 0 < c) (hd : c ≤ d) (hb : 0 ≤ C)
    (f : List Bool → ℝ) (hf : ∀ w, f w ∈ Icc (0:ℝ) (C*z^w.length))
    (hr : ∀ q ∈ Icc (0:ℝ) 1, ∀ n : ℕ, g.run q n true i ∈ Icc (0:ℝ) 1)
    (hu : ∀ q ∈ Icc (0:ℝ) 1, ∀ n : ℕ, ξ^n*g.run q n true i ≤ z^n)
    (hs : (1-z)⁻¹*(C*(z/(1-z)^2)) < c*gain g ξ) :
    StrictMonoOn (fun q => a*occupied g i ξ q/(d+duration q f)) (Icc (0:ℝ) 1) := by
  intro q hq t ht hqt
  have hw (q : ℝ) (h : q ∈ Icc (0:ℝ) 1) : c ≤ d+duration q f := by
    refine hd.trans (le_add_of_nonneg_right (tsum_nonneg fun n => ?_))
    exact (mix_bound (n := n) (M := C*z^n) h (f := f)
      (fun w hw => by simpa [hw] using hf w)).1
  have hh : occupied g i ξ q ∈ Icc (0:ℝ) ((1-z)⁻¹) := by
    refine ⟨tsum_nonneg fun n => mul_nonneg (pow_nonneg he.1 _) (hr q hq n).1,?_⟩
    rw [← tsum_geometric_of_lt_one hz.1 hz.2]
    exact (Cohort.finite he (hr q hq)).tsum_le_tsum (hu q hq)
      (summable_geometric_of_lt_one hz.1 hz.2)
  have hg := g.hb.trans g.hl.le
  exact increase (hw q hq) hc (hc.trans_le (hw t ht)) ha (sub_pos.mpr hqt) hh
    (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hg)
      (sub_nonneg.mpr g.hl.le))
    (mul_nonneg hb (div_nonneg hz.1 (sq_nonneg _))) (g.tenure hq ht hqt he i hr)
    (by linarith [(abs_le.mp (variation hz hq ht hqt hf)).2]) hs

end RenewableSelfRevision.Formation.Prevalence
