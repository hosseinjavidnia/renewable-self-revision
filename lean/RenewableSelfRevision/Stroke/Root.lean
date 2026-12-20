import RenewableSelfRevision.Stroke.Mode

/-! Any end equation gives two root bounds. At the sine root they coincide. -/
noncomputable section
namespace RenewableSelfRevision.Stroke
open Filter Finset Topology Markov Markov.Law Real Perron Perron.Block
open scoped Classical
variable {B : ℕ} (ρ : Coupling) (s : ℝ) (i : Fin (B+1)) (a : Bool × Bool)
variable {k q : ℝ}

def root (ρ : Coupling) (B : ℕ) (s : ℝ) := ((device ρ B).tilt mark s).eigen.root

theorem root_pos (B : ℕ) : 0 < root ρ B s := ((device ρ B).tilt mark s).eigen.pos

theorem root_bounds (hk : k ∈ Set.Icc (low B) (high B))
    (hb : sin (((B:ℝ)+2)*k) = q*sin (((B:ℝ)+1)*k)) :
    2*scale ρ s*cos k + min 0 (left ρ s-scale ρ s*q) ≤ root ρ B s ∧
    root ρ B s ≤ 2*scale ρ s*cos k + max 0 (left ρ s-scale ρ s*q) := by
  let e := ((device ρ B).tilt mark s).eigen
  have hp := fun i => mode_pos ρ s i k hk
  constructor
  · apply e.root_lower 0 hp
    intro i
    rw [Pi.smul_apply,smul_eq_mul,mode_op ρ s i k hb,add_mul]
    apply add_le_add le_rfl
    split
    · exact mul_le_mul_of_nonneg_right (min_le_right ..) (hp i).le
    · exact mul_nonpos_of_nonpos_of_nonneg (min_le_left ..) (hp i).le
  · apply e.root_upper 0 hp
    intro i
    rw [Pi.smul_apply,smul_eq_mul,mode_op ρ s i k hb,add_mul]
    apply add_le_add le_rfl
    split
    · exact mul_le_mul_of_nonneg_right (le_max_right ..) (hp i).le
    · exact mul_nonneg (le_max_left ..) (hp i).le

theorem at_angle (B : ℕ) (hs : 0 ≤ s) :
    root ρ B s = 2*scale ρ s*cos (angle ρ B s) := by
  have h := root_bounds ρ s (angle_mem ρ s B) (boundary ρ s B hs)
  rw [ident2,sub_self,min_self,max_self,add_zero] at h
  exact le_antisymm h.2 h.1

theorem high_bounds (B : ℕ) :
    2*scale ρ s*cos (high B) ≤ root ρ B s ∧
    root ρ B s ≤ 2*scale ρ s*cos (high B) + left ρ s := by
  simpa only [mul_zero,sub_zero,min_eq_left (lpos ρ s).le,max_eq_right (lpos ρ s).le,add_zero]
    using root_bounds ρ s (q:=0) (k:=high B) ⟨endpoints B,le_rfl⟩ (by rw [level,sin_pi,zero_mul])

theorem prefer_positive (B : ℕ) (hs : 0 ≤ s) : root ρ B s ≤ root ρ B (-s) := by
  have h := (root_bounds ρ (-s) (angle_mem ρ s B) (boundary ρ s B hs)).1
  rw [symmetry,lneg,ident2,min_eq_left (sub_nonneg.mpr (left_small ρ s hs)),add_zero] at h
  rw [at_angle ρ s B hs]
  exact h

theorem root_abs (B : ℕ) : root ρ B |s| ≤ root ρ B s := by
  rcases le_total 0 s with h|h
  · rw [abs_of_nonneg h]
  · simpa only [neg_neg,abs_of_nonpos h] using prefer_positive ρ (-s) B (neg_nonneg.mpr h)

end RenewableSelfRevision.Stroke
