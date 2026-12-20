import RenewableSelfRevision.Formation.Prevalence
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace RenewableSelfRevision.Tenure
open Filter Topology Formation Formation.Prevalence Set
open scoped Classical
variable {q C z r M : ℝ} {f : List Bool → ℝ} {n : ℕ}

theorem mix_diff (hq : q ∈ Icc (0:ℝ) 1)
    (h : ∀ w : List Bool, w.length = n → f w ∈ Icc (0:ℝ) M) :
    ∃ d : ℝ, HasDerivAt (fun x => mix x f n) d q ∧ |d| ≤ n*M := by
  induction n generalizing f with
  | zero => exact ⟨0,hasDerivAt_const _ _,by simp⟩
  | succ n ih =>
    have hh (i : Bool) (w : List Bool) (hw : w.length = n) :
        f (i::w) ∈ Icc (0:ℝ) M := h _ (by simp [hw])
    obtain ⟨a,ha,ha'⟩ := ih (f:=fun w => f (false::w)) (hh false)
    obtain ⟨b,hb,hb'⟩ := ih (f:=fun w => f (true::w)) (hh true)
    have h0 := mix_bound (n:=n) (f:=fun w => f (false::w)) hq (hh false)
    have h1 := mix_bound (n:=n) (f:=fun w => f (true::w)) hq (hh true)
    refine ⟨_,(((hasDerivAt_id' q).const_sub 1).mul ha).add ((hasDerivAt_id' q).mul hb),?_⟩
    have hu := mul_le_mul_of_nonneg_left (abs_le.mp ha').2 (sub_nonneg.mpr hq.2)
    have hv := mul_le_mul_of_nonneg_left (abs_le.mp hb').2 hq.1
    have hw := mul_le_mul_of_nonneg_left (abs_le.mp ha').1 (sub_nonneg.mpr hq.2)
    have hx := mul_le_mul_of_nonneg_left (abs_le.mp hb').1 hq.1
    rw [abs_le]
    push_cast
    constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]

theorem differentiable (hz : z ∈ Ico (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (h : ∀ w : List Bool, f w ∈ Icc (0:ℝ) (C*z^w.length)) :
    HasDerivAt (fun x => duration x f)
      (∑' n, deriv (fun x => mix x f n) q) q ∧
    |deriv (fun x => duration x f) q| ≤ C*(z/(1-z)^2) := by
  have he (n : ℕ) (w : List Bool) (hw : w.length = n) :
      f w ∈ Icc (0:ℝ) (C*z^n) := by simpa [hw] using h w
  have hs : Summable (mix q f) :=
    Summable.of_nonneg_of_le (fun n => (mix_bound (n:=n) (Ioo_subset_Icc_self hq) (he n)).1)
      (fun n => (mix_bound (n:=n) (Ioo_subset_Icc_self hq) (he n)).2)
      ((summable_geometric_of_lt_one hz.1 hz.2).mul_left C)
  have ht := (hasSum_coe_mul_geometric_of_norm_lt_one
    (r := z) (by rw [Real.norm_eq_abs,abs_of_nonneg hz.1]; exact hz.2)).mul_left C
  have ha (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun x => mix x f n) (deriv (fun x => mix x f n) y) y ∧
      ‖deriv (fun x => mix x f n) y‖ ≤ C*(n*z^n) := by
    obtain ⟨d,hd,hd'⟩ := mix_diff (Ioo_subset_Icc_self hy) (he n)
    rw [hd.deriv,Real.norm_eq_abs]
    exact ⟨hd,hd'.trans_eq (by ring)⟩
  have hh := hasDerivAt_tsum_of_isPreconnected (g:=fun n x => mix x f n)
    (g':=fun n y => deriv (fun x => mix x f n) y)
    ht.summable isOpen_Ioo isPreconnected_Ioo
    (fun n y hy => (ha n y hy).1) (fun n y hy => (ha n y hy).2) hq hs hq
  have he' : HasDerivAt (fun x => duration x f)
      (∑' n, deriv (fun x => mix x f n) q) q := hh
  refine ⟨he',?_⟩
  rw [he'.deriv,←ht.tsum_eq,←Real.norm_eq_abs]
  have hm := ht.summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (ha n q hq).2)
  exact (norm_tsum_le_tsum_norm hm).trans (hm.tsum_le_tsum (fun n => (ha n q hq).2) ht.summable)

end RenewableSelfRevision.Tenure
