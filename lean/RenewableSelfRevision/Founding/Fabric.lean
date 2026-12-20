import RenewableSelfRevision.Founding.Cohort
noncomputable section
namespace RenewableSelfRevision.Recovery.Tape.Desk
open Filter Set Topology Real RenewableSelfRevision.Learning RenewableSelfRevision.Formation MeasureTheory
open scoped ENNReal Classical
variable {i : Plant} {ε α τ : ℝ} {n : ℕ} (d : Desk i n ε α τ)

open RenewableSelfRevision.Hardware

/-- All species on the first layer have the same unit affinity.
After it sets, a parent distinguishes matching from nonmatching
species by an activated rate ratio, including on a bad first layer. -/
def seed (a : ℝ) := repair 1 (a-1) 1
def imprinted (a B t : ℝ) := repair 1 ((a-1)*exp (-B)) t

theorem race_range {w t : ℝ} (hw : 0 ≤ w) (ht : 0 < t) :
    repair 1 w t ∈ Ioc (0:ℝ) 1 := by
  have ha : 0 < 1+w := by linarith
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos ha ht)))
  rw [repair_eq _ _ _ ha]
  exact ⟨mul_pos (by positivity) hp,
    mul_le_one₀ ((div_le_iff₀ ha).mpr (by linarith)) hp.le (by linarith [exp_pos (-((1+w)*t))])⟩

/-- The probability for one particular compatible blank word is
computed from the same arrivals as every other first-layer word. -/
def copied (a B t : ℝ) (D N : ℕ) := seed a ^ D * imprinted a B t ^ N

theorem copying (D N : ℕ) {a : ℝ} (ha : 1 < a) :
    ∃ B t, 0 < B ∧ 0 < t ∧
      (seed a)^D/2 ≤ copied a B t D N ∧ copied a B t D N ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨B,t,hB,ht,hb⟩ := copy_budget N ha.le
  let δ := (a-1)*exp (-B)+exp (-t)
  have he := sub_pos.mpr ha
  have hw : 0 ≤ (a-1)*exp (-B) := by positivity
  have hr : seed a ∈ Ioc (0:ℝ) 1 := race_range he.le one_pos
  have hi : imprinted a B t ∈ Ioc (0:ℝ) 1 := race_range hw ht
  have hz : 1-δ ≤ imprinted a B t := by
    simpa [imprinted,δ] using attach (a:=a) (B:=B) (l₀:=1) one_pos hw
      (by linarith) ht.le (by simp)
  have hu : copied a B t D N ∈ Ioc (0:ℝ) 1 :=
    ⟨mul_pos (pow_pos hr.1 D) (pow_pos hi.1 N),mul_le_one₀ (pow_le_one₀ hr.1.le hr.2)
      (pow_pos hi.1 N).le (pow_le_one₀ hi.1.le hi.2)⟩
  let L : Growth (seed a) D (copied a B t D N) :=
    { p := fun j => seed a ^ j
      r := fun j => copied a B t D j
      layers := D
      links := N
      δ := δ
      live := hr
      bound := le_rfl
      initial := pow_zero _
      pick := fun j _ => (pow_succ' _ j).ge
      exchange := by simp [copied]
      nested := fun j _ => by
        simp only [copied,pow_zero,mul_one]
        exact mul_le_of_le_one_right (pow_pos hr.1 D).le (pow_le_one₀ hi.1.le hi.2)
      attach := fun j _ => (mul_le_mul_of_nonneg_right hz
        (mul_pos (pow_pos hr.1 D) (pow_pos hi.1 j)).le).trans_eq (by unfold copied;ring)
      loss := by unfold δ;positivity
      control := hb
      terminal := rfl }
  exact ⟨B,t,hB,ht,first_layer L hu.1.le,hu⟩

end RenewableSelfRevision.Recovery.Tape.Desk

