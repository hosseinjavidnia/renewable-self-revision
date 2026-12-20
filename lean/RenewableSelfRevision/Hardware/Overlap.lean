import RenewableSelfRevision.Hardware.Windows

open Finset
noncomputable section
namespace RenewableSelfRevision.Hardware.Decision

variable {S A : Type*} [Fintype S] (D B : Decision S A)

theorem close_sub (v w : S → ℝ) (s : S) :
    close D B (v-w) s = close D B v s - close D B w s := by
  simp only [close, truthful, leaf,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem close_scale (l : ℝ) (s : S) :
    close D B (l • 1) s = l * close D B 1 s := by
  simp only [close, truthful, leaf,Pi.smul_apply, smul_eq_mul,Pi.one_apply,mul_one,mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- Only the coordinates relevant to truthful continuation must regenerate.
A policy may still intervene using its entire paid history. The common
submeasure is on the future-relevant projection. -/
theorem refreshed {R δ L U : ℝ} (hr : 1 ≤ R) (hL : 0 < L)
    (hu : R * (U-δ) ≤ R*L-δ) (row : ∀ s, close D B 1 s ∈ Set.Icc L U)
    (z : (S → ℝ) →ₗ[ℝ] ℝ) (nn : ∀ f, 0 ≤ f → 0 ≤ z f) (core : δ ≤ z 1) (p : S → S → Prop)
    (dominates : ∀ f : S → ℝ, 0 ≤ f → (∀ s t, p s t → f s = f t) →
      ∀ s, z f ≤ close D B f s)
    {v : S → ℝ} (hv : span R v) (constant : ∀ s t, p s t → v s = v t) :
    span R (close D B v) := by
  obtain ⟨l,hl,hlo,hhi⟩ := hv
  have hc : ∀ s t, p s t → (v - l • (1 : S → ℝ)) s = (v - l • (1 : S → ℝ)) t := by
    intro s t h
    simp [constant s t h]
  have hc' : ∀ s t, p s t → ((R*l) • (1 : S → ℝ) - v) s =
      ((R*l) • (1 : S → ℝ) - v) t := by
    intro s t h
    simp [constant s t h]
  have l0 : 0 ≤ v - l • (1 : S → ℝ) := sub_nonneg.mpr (by intro s;simpa using hlo s)
  have l1 : 0 ≤ (R*l) • (1 : S → ℝ) - v := sub_nonneg.mpr (by intro s;simpa using hhi s)
  have hz := nn _ l0
  · refine ⟨l*L+z (v-l • 1),add_pos_of_pos_of_nonneg (mul_pos hl hL) hz,?_,?_⟩
    · intro i
      have hh := dominates _ l0 hc i
      rw [close_sub, close_scale] at hh
      linarith [mul_le_mul_of_nonneg_left (row i).1 hl.le]
    intro i
    have hh := dominates _ l1 hc' i
    rw [close_sub,close_scale,map_sub,map_smul,smul_eq_mul] at hh
    have hg := mul_le_mul_of_nonneg_left (row i).2 (show 0 ≤ R*l by positivity)
    have he := mul_le_mul_of_nonneg_right core (show 0 ≤ (R-1)*l by
      exact mul_nonneg (sub_nonneg.mpr hr) hl.le)
    have hl' := mul_le_mul_of_nonneg_right hu hl.le
    have hq := mul_le_mul_of_nonneg_right hr hz
    rw [map_sub,map_smul,smul_eq_mul] at hq ⊢
    linarith


end RenewableSelfRevision.Hardware.Decision


namespace RenewableSelfRevision.Hardware.Decision
open RenewableSelfRevision.Formation

variable {S A : Type*} [Fintype S] (D B : Decision S A)

theorem shared {R : ℝ} {v : S → ℝ} {s : S} {a : A} (h : span R v)
    (r : S → ℝ) (hr : ∀ i, r i ≤ D.next s a i)
    (ht : ∀ i, r i ≤ D.next s (D.choice s) i)
    (hg : R * (D.leaf 1 s a - ∑ i, r i) < D.truthful 1 s - ∑ i, r i) :
    D.leaf v s a < D.truthful v s := by
  obtain ⟨l,hl,hlo,hhi⟩ := h
  have hh : D.leaf v s a - ∑ i, r i*v i ≤ R*l*(D.leaf 1 s a - ∑ i, r i) := by
    simp only [leaf,Pi.one_apply,mul_one,← sum_sub_distrib,mul_sum,← sub_mul]
    exact sum_le_sum fun i _ => by
      rw [mul_comm (R*l)]
      exact mul_le_mul_of_nonneg_left (hhi _) (sub_nonneg.mpr (hr _))
  have hk : l*(D.truthful 1 s - ∑ i, r i) ≤ D.truthful v s - ∑ i, r i*v i := by
    simp only [truthful,leaf,Pi.one_apply,mul_one,← sum_sub_distrib,mul_sum,← sub_mul]
    exact sum_le_sum fun i _ => by
      rw [mul_comm l]
      exact mul_le_mul_of_nonneg_left (hlo _) (sub_nonneg.mpr (ht _))
  linarith [mul_lt_mul_of_pos_left hg hl]

/-- At silence the pulse may leave the incumbent deliberately or through
a missed displacement. Count that common outcome in both rows and allow
the comparison the full benefit of all unmatched paths. -/
def Pulse (s : S) (a : A) :=
  ∃ (r : S → ℝ) (q : ℝ), (∀ i, r i ≤ D.next s a i) ∧ (∀ i, r i ≤ D.next s (D.choice s) i) ∧
  0.00030 * 0.99 ≤ q ∧
  D.leaf 1 s a - ∑ i, r i ≤ q * 0.001 + 0.000004 ∧
  q * 0.80 - 0.00001 ≤ D.truthful 1 s - ∑ i, r i

theorem pulse_gap {s : S} {a : A} (h : D.Pulse s a) :
    D.leaf 1 s a + 0.00022 < D.truthful 1 s ∧
    ∀ v, span 1.04 v → D.leaf v s a < D.truthful v s := by
  obtain ⟨r,q,hr,ht,hq,hb,hg⟩ := h
  refine ⟨by linarith,fun _ hv => D.shared hv r hr ht ?_⟩
  linarith

def material : Plant → ℝ
  | .catalyst => 0.706
  | .exchange => 0.86

def maxOther : Plant → ℝ
  | .catalyst => 0.75
  | .exchange => 0.055

/-- Sufficient local tests at either physical port. They apply to the
return event if the rows include closure, to deadline survival otherwise. -/
structure Guards (i : Plant) : Prop where
  high_or_stay : ∀ s, i.lower < D.truthful 1 s
  rivals : ∀ s a, a ≠ D.choice s → D.leaf 1 s a ≤ maxOther i ∨ D.Pulse s a
  total : ∀ s, close D B 1 s ∈ Set.Icc i.strong i.upper
  preparation : ∀ s a, a ≠ B.choice s → B.leaf (D.truthful 1) s a ≤ material i

theorem powered [Fintype A] (K : ∀ n, (cycle D B n).Alter)
    (i : Plant) (h : Guards D B i) (n : ℕ)
    (refresh : ∀ n, span 1.04 (run D B n) → span 1.04 (run D B (n+1))) :
    attacked (cycle D B) K 1 (2*n) ≤ run D B n ∧
    ∀ s, changed (cycle D B) K (2*n) s → attacked (cycle D B) K 1 (2*n) s < run D B n s := by
  apply simple D B K (by norm_num : (1:ℝ) ≤ 1.04) refresh
  · intro v hv s a ha
    rcases h.rivals s a ha with hm|hp
    · refine D.robust_leaf hv (lt_of_le_of_lt ?_ (h.high_or_stay s))
      exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 1.04)).trans
        (by cases i <;> norm_num [maxOther,Plant.lower])
    exact (D.pulse_gap hp).2 v hv
  intro s a ha
  exact ((mul_le_mul_of_nonneg_left (h.preparation s a ha) (by norm_num : (0:ℝ) ≤ 1.04)).trans_lt
    (show 1.04 * material i < i.strong by cases i <;> norm_num [material,Plant.strong])).trans_le
      (h.total s).1

theorem overlap (i : Plant) : (1.04:ℝ) * (i.upper - 0.78) ≤ 1.04*i.strong - 0.78 := by
  cases i <;> norm_num [Plant.upper,Plant.strong]

end RenewableSelfRevision.Hardware.Decision
