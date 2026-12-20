import RenewableSelfRevision.Kinetic.Arms
import RenewableSelfRevision.Learning.Precision

/-! A calibrated bias floor and an observable sign certificate. The count
statement is conditional on the counts being paid and attained. -/
noncomputable section
namespace RenewableSelfRevision.Kinetic
open Learning Set Real Finset Filter
open scoped Topology

variable {I : Type*} [Fintype I] {h γ δ : ℝ} (w M a b V : I → ℝ)

def fixed (h : ℝ) := ∑ i, w i * bias (M i) (a i) (b i) h
def width (h δ : ℝ) (n : ℕ) := ∑ i, w i * derivativeWidth (M i) (a i) (b i) h (V i) δ n

theorem floor (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ V i) (hh : 0 < h) (δ : ℝ) (n : ℕ) :
    fixed w M a b h ≤ width w M a b V h δ n :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (derivative_floor _ _ _ _ _ _ _ hh (hv i)) (hw i)

theorem no_precision (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, 0 ≤ V i) (hh : 0 < h)
    (hg : γ ≤ fixed w M a b h) (δ : ℝ) :
    ¬∃ n, width w M a b V h δ n < γ := by
  rintro ⟨n,hn⟩
  exact hn.not_ge (hg.trans (floor w M a b V hw hv hh δ n))

theorem eventually_narrow (hd : 0 < δ) (hu : δ ≤ 1) (he : fixed w M a b h < γ/2) :
    ∀ᶠ n : ℕ in atTop, width w M a b V h δ n < γ/2 := by
  have hl : Tendsto (width w M a b V h δ) atTop (𝓝 (fixed w M a b h)) :=
    tendsto_finset_sum _ (fun i _ => (derivative_limit hd hu _ _ _ _ _).const_mul (w i))
  exact hl.eventually (gt_mem_nhds he)

theorem excludes {g y r : ℝ} (hg : γ ≤ |g|) (hr : r < γ/2) (he : |y-g| ≤ r) :
    ((0 < g ∧ 0 < y) ∨ (g < 0 ∧ y < 0)) ∧ 0 ∉ Icc (y-r) (y+r) := by
  have hu := (abs_nonneg _).trans he
  refine ⟨stored_sign he (by linarith),?_⟩
  intro hi
  obtain ⟨h₁,h₂⟩ := hi
  have hh : |y| ≤ r := abs_le.mpr ⟨by linarith,by linarith⟩
  have ha := abs_sub_le g y 0
  rw [sub_zero,sub_zero,abs_sub_comm g] at ha
  linarith

theorem finite_sign (hw : ∀ i, 0 ≤ w i) (hd : 0 < δ) (hu : δ ≤ 1)
    (hh : 0 < h) (he : fixed w M a b h < γ/2)
    (f : I → ℝ → ℝ) (hf : ∀ i, ContDiff ℝ 3 (f i))
    (hm : ∀ i, ∀ x ∈ Icc (-h) h, |iteratedDeriv 3 (f i) x| ≤ M i)
    (hg : γ ≤ |gradient w (fun i => deriv (f i) 0)|) :
    ∀ᶠ n : ℕ in atTop, ∀ xp xm sp sm : I → ℝ,
      (∀ i, |sp i - f i h| ≤ a i) → (∀ i, |sm i - f i (-h)| ≤ b i) →
      (∀ i, |xp i - sp i| ≤ V i*radius δ n) → (∀ i, |xm i - sm i| ≤ V i*radius δ n) →
      let G := gradient w (fun i => deriv (f i) 0)
      let Y := gradient w (fun i => (xp i - xm i)/(2*h))
      let r := width w M a b V h δ n
      |Y-G| ≤ r ∧ ((0 < G ∧ 0 < Y) ∨ (G < 0 ∧ Y < 0)) ∧ 0 ∉ Icc (Y-r) (Y+r) := by
  filter_upwards [eventually_narrow w M a b V hd hu he] with n hn
  intro xp xm sp sm tp tm ep em
  have hd' (i : I) : |(xp i-xm i)/(2*h) - deriv (f i) 0| ≤
      derivativeWidth (M i) (a i) (b i) h (V i) δ n := by
    refine (paid_difference (V:=V i) (r:=radius δ n/2) hh (hf i) (hm i)
      (tp i) (tm i) ((ep i).trans_eq (by ring)) ((em i).trans_eq (by ring))).trans_eq ?_
    unfold derivativeWidth bias
    ring
  have hE := weighted_error w _ _ _ hw hd'
  exact ⟨hE,excludes hg hn hE⟩

end RenewableSelfRevision.Kinetic
