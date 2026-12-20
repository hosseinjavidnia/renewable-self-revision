import RenewableSelfRevision.Founding.Fabric
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open RenewableSelfRevision.Hardware

/-- Two seat contacts, g trench contacts including the separate
capture point, independent processing material and an alignment
stroke. The dwell clocks and fixing pulses follow contact. -/
def settlers (x y : ℝ) (g : ℕ) :=
  contacts 2 (fun _ => 1) x * contacts g (fun _ => 1) y

def fixture (a B t : ℝ) (D N : ℕ) (x y : ℝ) (g J : ℕ) :=
  settlers x y g * (((1/2:ℝ)*(repair 1 1 1 * exp (-1))^J)*copied a B t D N)

def fixing (g J : ℕ) :=
  (1/2:ℝ)*(repair 1 1 1 * exp (-1))^J * exp (-1)^2 * exp (-1)^g

theorem small_end (x : ℝ) (n : ℕ) (hx : x ∈ Ioc (0:ℝ) 1) :
    contacts n (fun _ => 1) x ∈ Ioc 0 1 := by
  obtain ⟨hl,hu⟩ := contact_bounds (a:=fun _ : Fin n => (1:ℝ)) (h:=1)
    one_pos (fun _ => ⟨le_rfl,le_rfl⟩) (Ioc_subset_Icc_self hx)
  rw [one_pow,one_mul] at hu
  exact ⟨lt_of_lt_of_le (mul_pos (pow_pos (mul_pos one_pos (exp_pos _)) n)
    (pow_pos hx.1 n)) hl, hu.trans (pow_le_one₀ hx.1.le hx.2)⟩

theorem adhesion (g J D N : ℕ) {a : ℝ} (ha : 1 < a) :
    0 < fixing g J ∧ ∃ B t, 0 < B ∧ 0 < t ∧
      ∀ x y, x ∈ Ioc (0:ℝ) 1 → y ∈ Ioc (0:ℝ) 1 →
      let f := fixture a B t D N x y g J
      f ∈ Ioc (0:ℝ) 1 ∧ production (fixing g J) x y (seed a) g D ∈ Ioc 0 f := by
  obtain ⟨B,t,hB,ht,hc,hv⟩ := copying D N ha
  have hh := race_range (w:=1) zero_le_one (t:=1) one_pos
  have hp := mul_pos hh.1 (exp_pos (-1))
  have hk : 0 < fixing g J := by unfold fixing;positivity
  refine ⟨hk,B,t,hB,ht,fun x y hx hy => ?_⟩
  intro f
  have hu := mul_le_one₀ hh.2 (exp_pos (-1)).le (exp_le_one_iff.mpr (by norm_num))
  have hq := pow_le_one₀ hp.le hu (n:=J)
  have he := mul_pos (show (0:ℝ) < 1/2 by norm_num) (pow_pos hp J)
  have ha' := mul_le_one₀ (show (1:ℝ)/2 ≤ 1 by norm_num) (pow_pos hp J).le hq
  have hf : 0 < seed a := (race_range (sub_nonneg.mpr ha.le) one_pos).1
  have hr := small_end _ 2 hx
  have hs := small_end _ g hy
  have hl := (geometry (fun _ => 1) (fun _ : Fin g => 1) (h:=1)
    one_pos (fun _ => ⟨le_rfl,le_rfl⟩) (fun _ => ⟨le_rfl,le_rfl⟩) (Ioc_subset_Icc_self hx)
    (Ioc_subset_Icc_self hy) he).2
  simp only [one_mul] at hl
  have hx' := hx.1
  have hy' := hy.1
  have hr' : 0 < production (fixing g J) x y (seed a) g D := by unfold production;positivity
  refine ⟨⟨mul_pos (mul_pos hr.1 hs.1) (mul_pos he hv.1),mul_le_one₀
     (mul_le_one₀ hr.2 hs.1.le hs.2) (mul_pos he hv.1).le (mul_le_one₀ ha' hv.1.le hv.2)⟩,
     hr',?_⟩
  unfold production fixing
  rw [←mul_assoc]
  exact (mul_le_mul hl hc (by positivity)
    (mul_pos (mul_pos he hr.1) hs.1).le).trans_eq (by unfold f fixture settlers;ring)

end RenewableSelfRevision.Recovery.Tape.Desk

