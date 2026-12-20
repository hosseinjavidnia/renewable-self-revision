import RenewableSelfRevision.Formation.Races

open RenewableSelfRevision.Learning Set Filter Real Topology
noncomputable section
namespace RenewableSelfRevision.Formation

/-- Sufficient open conditions on the measured common-state factors,
after a productive report. C, U are continuation through preparation
and first repair on matched and mismatched promotions respectively.
They exclude the second repair. M, N are the corresponding probabilities
without promotion. w excludes all work already charged to these factors. -/
def win (p C U M N w H L : ℝ) :=
  max (max (p*C*L + (1-p)*U*H) (p*N*L + (1-p)*M*H)) 0.8 <
    w*(p*C*H + (1-p)*U*L)

theorem wins {p C U M N w H L : ℝ}
    (hp : 0.995 < p) (hp1 : p ≤ 1) (hc : 0.999^2 * race 50 ≤ C)
    (hu : U ∈ Icc (0:ℝ) 1) (hm : M ≤ 1) (hn : N ≤ 1)
    (hc1 : C ≤ 1) (hw : 0.995 ≤ w) (hH : H = race 5) (hL : L = race 3) :
    win p C U M N w H L := by
  subst H L
  obtain ⟨hl,hu'⟩ := race_bounds (j := 3) (by norm_num)
  obtain ⟨hh,hhi⟩ := race_bounds (j := 5) (by norm_num)
  have hc0 : 0 ≤ C := by linarith [paired.2.2.2.2]
  have hl0 : 0 ≤ race 3 := by linarith
  have hh0 : 0 ≤ race 5 := by linarith
  have h0 := mul_le_mul_of_nonneg_right hc hh0
  have h1 : 0.999^2 * 0.815 ≤ C * race 5 := by linarith [paired.1]
  have h2 := mul_le_mul hp.le h1 (by norm_num) (by linarith)
  have h3 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hu.1) hl0
  have h4 : 0.995 * (0.995 * (0.999^2 * 0.815)) ≤
      w*(p*C*race 5 + (1-p)*U*race 3) :=
    mul_le_mul hw (by linarith) (by norm_num) (by linarith)
  have aux : ∀ a b : ℝ, a ≤ 1 → b ≤ 1 → p*a*race 3 + (1-p)*b*race 5 < 0.8 := by
    intro a b ha hb
    have hu1 : p*a ≤ 1 := by linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ p by linarith)]
    have hu2 : (1-p)*b ≤ 0.005 := by
      linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp1)]
    linarith [mul_le_mul_of_nonneg_right hu1 hl0, mul_le_mul_of_nonneg_right hu2 hh0]
  have hw' : 0.8 < w*(p*C*race 5 + (1-p)*U*race 3) := by linarith
  exact max_lt (max_lt ((aux _ _ hc1 hu.2).trans hw') ((aux _ _ hn hm).trans hw')) hw'

theorem open_win {T : Type*} [TopologicalSpace T] {x : T} (p C U M N w H L : T → ℝ)
    (hp : ContinuousAt p x) (hc : ContinuousAt C x) (hu : ContinuousAt U x)
    (hm : ContinuousAt M x) (hn : ContinuousAt N x) (hw : ContinuousAt w x)
    (hH : ContinuousAt H x) (hL : ContinuousAt L x)
    (hx : win (p x) (C x) (U x) (M x) (N x) (w x) (H x) (L x)) :
    ∀ᶠ y in 𝓝 x, win (p y) (C y) (U y) (M y) (N y) (w y) (H y) (L y) := by
  exact ContinuousAt.eventually_lt
    (f := fun y => max (max (p y*C y*L y + (1-p y)*U y*H y)
      (p y*N y*L y + (1-p y)*M y*H y)) 0.8)
    (g := fun y => w y*(p y*C y*H y + (1-p y)*U y*L y)) (by fun_prop) (by fun_prop) hx

theorem floors {p C U M N w H L : ℝ} (h : win p C U M N w H L)
    (F : Fin 4 → ℝ) (hF : ∀ i, -1 + (1+0.85)*(w*(p*C*H + (1-p)*U*L)) ≤ F i) :
    ∀ i, 0.48 < F i := by
  intro i
  have hh := (le_max_right _ _).trans_lt h
  linarith [hF i]

end RenewableSelfRevision.Formation
