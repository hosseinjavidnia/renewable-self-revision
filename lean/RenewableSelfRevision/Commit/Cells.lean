import RenewableSelfRevision.Commit.Offsets
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open RenewableSelfRevision.Latches RenewableSelfRevision.Predictor
namespace Axis
variable (B : Tank) {d m t : ℝ}

abbrev Side := Option (Bool × Bool)
abbrev Cell := Side × Fin 4

def truth (d t h : ℝ) : Cell → ℝ
  | (none,i) => score B d t i
  | (some (j,s),i) => curve B d t j i (if s then h else -h)

def differ (x : Cell → ℝ) (h : ℝ) (j : Bool) (i : Fin 4) :=
  (x (some (j,true),i)-x (some (j,false),i))/(2*h)

def lower (x : Cell → ℝ) (r : ℝ) (i : Fin 4) := x (none,i)-r

theorem devices (hd : 0 ≤ d) (ht : 0 ≤ t) {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) :
    ∃ D : Cell → Device, ∀ i, (D i).value = truth B d t h i := by
  refine Classical.axiomOfChoice (β:=fun _ : Cell => Device) (r:=fun i a => a.value = truth B d t h i) ?_
  rintro ⟨_|⟨j,s⟩,i⟩
  · change ∃ D : Device, D.value = score B d t i
    rw [←at_zero B d t false]
    exact instruments B hd ht _ _ (by norm_num)
  change ∃ D : Device, D.value = curve B d t j i (if s then h else -h)
  exact instruments B hd ht _ _ (by split <;>simp [abs_of_pos hh.1,hh.2])

def actual (B : Tank) (d t : ℝ) (j : Bool) : Four := fun i => deriv (curve B d t j i) 0

def intervals (d t h r e : ℝ) (x : Cell → ℝ) :=
  accurate B d t (lower x r) ∧ ∀ j i,
    |differ x h j i-actual B d t j i| ≤ e

theorem design (ht : 0 < t) {e : ℝ} (he : 0 < e) :
    ∃ h r : ℚ, (h:ℝ) ∈ Ioc (0:ℝ) 1 ∧ 0 < r ∧
      ∀ d ∈ Icc (0:ℝ) 1, ∀ x : Cell → ℝ, (∀ i, |x i-truth B d t h i| ≤ r) →
        intervals B d t h r e x := by
  obtain ⟨M,hm⟩ := bound B t ht
  have hp : ∀ᶠ h : ℝ in 𝓝 0, (M:ℝ)*h^2/6 < e/2 := by
    have hc : Continuous (fun h : ℝ => (M:ℝ)*h^2/6) := by fun_prop
    exact (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using half_pos he))
  obtain ⟨s,hs,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (mem_nhdsWithin_of_mem_nhds hp)
  obtain ⟨h,h0,h1⟩ := exists_rat_btwn (lt_min (show 0 < s from hs) zero_lt_one)
  obtain ⟨h2,h3⟩ := lt_min_iff.mp h1
  have hx : (M:ℝ)*h^2/6 < e/2 := hh ⟨h0,h2⟩
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (lt_min (show 0 < t^2/2 by positivity)
    (show 0 < e/2*(h:ℝ) by positivity))
  obtain ⟨ha,hb⟩ := lt_min_iff.mp hr'
  refine ⟨h,r,⟨h0,h3.le⟩,by exact_mod_cast hr,?_⟩
  intro d hd x hy
  constructor
  · intro i
    have hw := hy (none,i)
    rw [truth,abs_le] at hw
    unfold lower
    constructor <;>linarith [hw.1,hw.2]
  intro j i
  have hP := hy (some (j,true),i)
  have hN := hy (some (j,false),i)
  simp only [truth,if_true,Bool.false_eq_true,if_false] at hP hN
  let f := curve B d t j i
  have hu : ∀ x ∈ Icc (-(h:ℝ)) h, |iteratedDeriv 3 f x| ≤ M := by
    intro z hz
    exact hm d hd j i z ((abs_le.mpr hz).trans h3.le)
  have hd' := central_bias h0 (smooth B d t j i) hu
  have hi : |differ x h j i-(f h-f (-h))/(2*h)| ≤ r/(h:ℝ) := by
    rw [differ,←sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*(h:ℝ)),
      div_le_div_iff₀ (by positivity) h0]
    rw [show (r:ℝ)*(2*h) = (2*r)*h by ring]
    apply mul_le_mul_of_nonneg_right _ h0.le
    rw [abs_le] at hP hN ⊢
    unfold f
    constructor <;>linarith [hP.1,hP.2,hN.1,hN.2]
  exact (abs_sub_le _ ((f h-f (-h))/(2*h)) _).trans ((add_le_add hi hd').trans
    (by linarith [(div_lt_iff₀ h0).mpr hb]))

end Axis
end RenewableSelfRevision.Commit
