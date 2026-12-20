import RenewableSelfRevision.Ensemble.Profiles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

open Real Set Matrix Finset Filter Topology
open RenewableSelfRevision.Supply RenewableSelfRevision.Sparse
noncomputable section
namespace RenewableSelfRevision.Ensemble.Profiles

def gap (t : ℝ) (M : ℕ) := t/((M:ℝ)+1/2)
def wave (t : ℝ) (M i : ℕ) := cos (t-i*gap t M)
def mode (b u q v t : ℝ) (M : ℕ) :=
  ideal b u v - 2*debit u q v*(1-cos (gap t M))

variable {b u q v t : ℝ} {M i n : ℕ}

theorem reflected (t : ℝ) (M : ℕ) : wave t M (M+1) = wave t M M := by
  unfold wave gap
  push_cast
  rw [←cos_neg (t - M * _)]
  congr 1
  field_simp
  ring

theorem spectrum (L : Law b u q v) (hd : q = demand b u v)
    (hi : 0 < i) (hm : i ≤ M) (t : ℝ) :
    action b u q v M i (wave t M) = mode b u q v t M * wave t M i := by
  have he := compare L
  rw [←hd,sub_self,mul_zero] at he
  have hw : wave t M (min M (i+1)) = wave t M (i+1) := by
    rcases hm.eq_or_lt with h|h
    · subst i;rw [min_eq_left (by omega),reflected]
    rw [min_eq_right h]
  rw [expansion hi hm,sub_eq_zero.mp he,hw]
  unfold wave mode
  rw [Nat.cast_sub hi,Nat.cast_one,Nat.cast_add,Nat.cast_one,
    show t-((i:ℝ)+1)*gap t M = t-i*gap t M-gap t M by ring,
    show t-((i:ℝ)-1)*gap t M = t-i*gap t M+gap t M by ring,
    cos_sub (t-i*gap t M),cos_add (t-i*gap t M)]
  ring

theorem shape (ht : t ∈ Set.Ioc (0:ℝ) (π/2)) (hi : i ≤ M) :
    cos t ≤ wave t M i ∧ wave t M i ≤ 1 := by
  have he : (i:ℝ) ≤ M := by exact_mod_cast hi
  have hp := ht.1
  refine ⟨cos_le_cos_of_nonneg_of_le_pi ?_ (ht.2.trans (by linarith [pi_pos])) ?_,
    cos_le_one _⟩
  · rw [sub_nonneg,gap,←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  exact sub_le_self _ (by unfold gap;positivity)

theorem primer (hM : 0 < M) : 1/((M:ℝ)+1) ≤ wave (π/2) M 1 := by
  have he : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [wave,Nat.cast_one,one_mul,Real.cos_pi_div_two_sub]
  refine le_trans ?_ (mul_le_sin (by unfold gap; positivity) ?_)
  · unfold gap
    field_simp
    linarith
  unfold gap
  exact div_le_self pi_div_two_pos.le (by linarith)

theorem full (hM : 0 < M) : 1/2 ≤ wave (π/2) M M := by
  have he : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [wave,Real.cos_pi_div_two_sub]
  refine le_trans ?_ (mul_le_sin (by unfold gap; positivity) ?_)
  · unfold gap
    field_simp
    linarith
  rw [gap,←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith [pi_pos]

theorem gap_limit (t : ℝ) : Tendsto (gap t) atTop (𝓝 0) :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_div_atTop _

theorem mode_limit (b u q v t : ℝ) :
    Tendsto (mode b u q v t) atTop (𝓝 (ideal b u v)) := by
  simpa [mode] using (tendsto_const_nhds (x:=ideal b u v)).sub
    (((continuous_cos.tendsto 0).comp (gap_limit t)).const_sub 1 |>.const_mul (2*debit u q v))

theorem critical_lower (L : Law b u q v) (hd : q = demand b u v) :
    ∀ᶠ M : ℕ in atTop, let r := mode b u q v (π/2) M
    0 < r ∧ r ≤ rho (stock b u q v M) ∧
    ∀ n : ℕ, 1/2*r^n ≤ safe b u q v M M n ∧
      1/((M:ℝ)+1)*r^n ≤ safe b u q v M 1 n := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (mode_limit b u q v (π/2)).eventually_const_lt L.pos] with M hM hr
  have hp : 0 < wave (π/2) M 1 := lt_of_lt_of_le (by positivity) (primer hM)
  obtain ⟨he,h⟩ := subtest L hM hr.le (wave (π/2) M)
    (by simp [wave]) hp (fun i _ => cos_le_one _)
    (fun i hi hm => (spectrum L hd hi hm _).ge)
  exact ⟨hr,he,fun n => ⟨(mul_le_mul_of_nonneg_right (full hM) (pow_pos hr n).le).trans
    (h _ le_rfl _),(mul_le_mul_of_nonneg_right (primer hM) (pow_pos hr n).le).trans
      (h _ hM _)⟩⟩

theorem critical_upper (L : Law b u q v) (hd : q = demand b u v)
    (ht : t ∈ Set.Ioo (0:ℝ) (π/2)) :
    ∀ᶠ M : ℕ in atTop, let r := mode b u q v t M
    0 < r ∧ rho (stock b u q v M) ≤ r ∧
    ∀ i ≤ M, ∀ n : ℕ, Supply.scalar b u q v M i n ≤ (cos t)⁻¹*r^n := by
  have hc := cos_pos_of_mem_Ioo (show t ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [pi_pos,ht.1],ht.2⟩)
  have he : Tendsto (fun M => b*((1-q)*cos t+q*wave t M 1)) atTop (𝓝 (b*cos t)) := by
    have hh := ((continuous_cos.tendsto (t-0)).comp ((gap_limit t).const_sub t)).const_mul q
    convert (hh.const_add ((1-q)*cos t)).const_mul b using 1
    · simp [wave]
    simp;left;ring
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (mode_limit b u q v t).eventually_const_lt L.pos,
    he.eventually_lt ((mode_limit b u q v t).mul_const (cos t))
      (mul_lt_mul_of_pos_right L.hi hc)] with M hM hr h
  refine ⟨hr,supertest L hc hr.le (wave t M) (fun i hi => shape ⟨ht.1,ht.2.le⟩ hi) ?_⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl|hp
  · simpa [action,receipt,min_eq_right (show 1 ≤ M from hM),wave] using h.le
  exact (spectrum L hd hp hi _).le
end RenewableSelfRevision.Ensemble.Profiles
