import RenewableSelfRevision.Commit.Probe
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Predictor
namespace Anchor
variable {C x h e r : ℝ}

def upright (C : ℝ) := C ∈ Ioc (999/1000:ℝ) 1
theorem live (hc : upright C) : C ∈ Ioc (0:ℝ) 1 :=
  ⟨lt_trans (by norm_num) hc.1,hc.2⟩

def intact (C x : ℝ) := C*repair (rate x) 1 2

theorem reached (hc : upright C) (x : ℝ) : intact C x ∈ Ioo (0:ℝ) 1 :=
  Trial.dot (live hc) (repair_range (legal _) zero_le_one (by norm_num))

theorem basal (hc : upright C) : 4/5 < intact C 0 := by
  have hh := repair_range (k:=50) (h:=1) (t:=2) (by norm_num) zero_le_one (by norm_num)
  have he := repair_range (k:=5) (h:=1) (t:=2) (by norm_num) zero_le_one (by norm_num)
  have hb := mul_le_of_le_one_right (show 0 ≤ 999/1000*repair 50 1 2 by
    exact mul_nonneg (by norm_num) hh.1.le) he.2.le
  simpa [intact,rate] using high_repair.trans_le
    (hb.trans (mul_le_mul_of_nonneg_right hc.1.le hh.1.le))

inductive Query | mean | confirm | more | less
  deriving Fintype, DecidableEq

open Query

def perturb (h : ℝ) : Query → ℝ
  | more => h
  | less => -h
  | _ => 0
def apparatus (hc : upright C) (h : ℝ) (i : Query) :=
  Trial.flip (intact C (perturb h i)) (Ioo_subset_Icc_self (reached hc _))
theorem sense (hc : upright C) (h : ℝ) (i : Query) :
    (apparatus hc h i).value = intact C (perturb h i) := Trial.hit _ _

def reading (y : Query → ℚ) (h : ℚ) := (y more-y less)/h

theorem positive_design :
    ∃ h e r : ℚ, (h:ℝ) ∈ Ioc (0:ℝ) (1/2) ∧ 0 < e ∧ 0 < r ∧ (r:ℝ) < 1/100 ∧
      ∀ C, upright C → ∀ y : Query → ℚ,
        (∀ i, |(y i:ℝ)-intact C (perturb h i)| ≤ r) →
        |(reading y h:ℝ)-deriv (margin C) 0| ≤ e ∧ e < reading y h := by
  obtain ⟨M,hm⟩ := scale
  obtain ⟨e,he,he'⟩ := exists_rat_btwn (show 0 < deriv test 0/4 from
    div_pos true_row (by norm_num))
  obtain ⟨h,hh,hh',N,_,hN⟩ := matched_finite (fun _ : Unit => (M:ℝ))
    (fun _ => 1) (fun _ => 1) (fun _ => zero_lt_one) (fun _ => le_rfl)
    (half_pos he) (show (0:ℝ) < 1/2 by norm_num)
  have hh₀ : 0 < (h:ℝ) := by exact_mod_cast hh
  have hz : (M:ℝ)*h^2/6 < e/2 := by
    have hu := hN N le_rfl ()
    simp only [derivativeWidth,bias,zero_add,zero_div,one_mul] at hu
    exact lt_of_le_of_lt (le_add_of_nonneg_left (div_nonneg (Real.sqrt_nonneg _) hh₀.le)) hu
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min (show 0 < (e:ℝ)/4*h by positivity)
    (by norm_num : (0:ℝ) < 1/100))
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hr'
  refine ⟨h,e,r,⟨hh₀,hh'.le⟩,by exact_mod_cast he,by exact_mod_cast hr,hr₂,?_⟩
  intro C hc y hy
  have hu := live hc
  have hit := central_bias hh₀ (entire C) (M:=M) (fun x hx =>
    hm C ⟨hu.1.le,hu.2⟩ x ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have ha := abs_le.mp (hy more)
  have hb := abs_le.mp (hy less)
  simp only [perturb,intact] at ha hb
  have hb' : |(reading y h:ℝ)-(margin C h-margin C (-h))/(2*h)| ≤ 2*(r/(h:ℝ)) := by
    simp only [reading,Rat.cast_div,Rat.cast_sub,margin,test]
    have hg : 0 < 2*(h:ℝ) := by positivity
    rw [abs_le]
    constructor <;>field_simp <;>linarith [ha.1,ha.2,hb.1,hb.2]
  have hv := (abs_sub_le _ _ _).trans (add_le_add hb' hit)
  have hw : |(reading y h:ℝ)-deriv (margin C) 0| ≤ e :=
    hv.trans (by linarith [(div_lt_iff₀ hh₀).mpr hr₁])
  refine ⟨hw,?_⟩
  rw [slope] at hw
  have hp := mul_lt_mul_of_pos_right hc.1 true_row
  exact_mod_cast (show (e:ℝ) < reading y h by linarith [(abs_le.mp hw).1])

end Anchor
end RenewableSelfRevision.Commit
