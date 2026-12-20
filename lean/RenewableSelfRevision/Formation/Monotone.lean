import RenewableSelfRevision.Formation.History

open Real Set Finset Filter Topology
noncomputable section
namespace RenewableSelfRevision.Formation

/-- One pellet, with no change in operative state on a paid bypass. -/
structure Greedy (S : Type*) where
  P : (S → ℝ) →ₗ[ℝ] (S → ℝ)
  mono : Monotone P
  u : ℝ
  b : ℝ
  l : ℝ
  hu : u ∈ Ioc (0:ℝ) 1
  hb : 0 ≤ b
  hl : b < l
  live : ∀ i, l ≤ P 1 i

namespace Greedy
variable {S : Type*} (g : Greedy S)

def blend (q : ℝ) (f : Bool → S → ℝ) := (1-q) • f false + q • f true

def next (q : ℝ) (f : Bool → S → ℝ) : Bool → S → ℝ
  | false => g.b • blend q f
  | true => ((1-g.u)*g.b) • f true + g.u • g.P (blend q f)

def run (q : ℝ) : ℕ → Bool → S → ℝ
  | 0 => fun _ => 1
  | n+1 => g.next q (run q n)

def good (f : Bool → S → ℝ) := ∀ j, g.b • f j ≤ g.P (f j)

variable {q t : ℝ}

theorem mix_good {f : Bool → S → ℝ} (h : g.good f) (hq : q ∈ Icc (0:ℝ) 1) :
    g.b • blend q f ≤ g.P (blend q f) := by
  rw [blend,map_add,map_smul,map_smul,smul_add,smul_comm g.b,smul_comm g.b q]
  exact add_le_add (smul_le_smul_of_nonneg_left (h _) (sub_nonneg.mpr hq.2))
    (smul_le_smul_of_nonneg_left (h _) hq.1)

theorem invariant (hq : q ∈ Icc (0:ℝ) 1) (n : ℕ) :
    g.good (g.run q n) ∧ g.run q n false ≤ g.run q n true := by
  have ha := mul_nonneg (sub_nonneg.mpr g.hu.2) g.hb
  induction n with
  | zero =>
    exact ⟨fun _ i => by simpa [run] using g.hl.le.trans (g.live i), le_rfl⟩
  | succ n ih =>
    have hh := g.mix_good ih.1 hq
    have hu := g.hu.1.le
    rw [run]
    constructor
    · rintro (_|_)
      · simp only [next,map_smul]
        exact smul_le_smul_of_nonneg_left hh g.hb
      · simp only [next,map_add,map_smul]
        rw [smul_add,smul_comm g.b,smul_comm g.b g.u]
        exact add_le_add (smul_le_smul_of_nonneg_left (ih.1 true) ha)
          (smul_le_smul_of_nonneg_left (by rw [← map_smul]; exact g.mono hh) hu)
    intro i
    have hf : blend q (g.run q n) i ≤ g.run q n true i := by
      simp only [blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (ih.2 i) (sub_nonneg.mpr hq.2)]
    have hi := mul_le_mul_of_nonneg_left (hh i) hu
    simp only [next,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
    linarith [mul_le_mul_of_nonneg_left hf ha]

theorem increasing (hq : q ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hd : q ≤ t) (n : ℕ) :
    g.run q n ≤ g.run t n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hh : blend q (g.run q n) ≤ blend t (g.run t n) := by
      intro i
      simp only [blend,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left (ih false i) (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left (ih true i) ht.1,
        mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr ((g.invariant hq n).2 i))]
    rw [run,run]
    rintro (_|_)
    · exact smul_le_smul_of_nonneg_left hh g.hb
    · exact add_le_add (smul_le_smul_of_nonneg_left (ih true)
        (mul_nonneg (sub_nonneg.mpr g.hu.2) g.hb))
        (smul_le_smul_of_nonneg_left (g.mono hh) g.hu.1.le)

end Greedy
end RenewableSelfRevision.Formation
