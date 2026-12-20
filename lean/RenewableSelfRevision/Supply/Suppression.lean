import RenewableSelfRevision.Supply.Prune

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler UnitLaw Sparse
open scoped Classical
variable {S E A J I X : Type} [Fintype X] [Fintype E] {M : Menu S E A J}
  {o : S} {c : E → ℕ} {N : ℕ} {L : M.UnitLaw X} {i j : X}
  {q : E → ℕ} {t b d ε : ℝ} {P : M.Plant o I} {n : ℕ} {σ : ℕ → X → A}

theorem conditional_decay {f g : ℕ → ℝ} {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hb : r < b)
    (hu : ∀ n : ℕ, f n ≤ C*r^n) (hn : ∀ n, 0 ≤ g n)
    (hl : b ≤ liminf (fun n : ℕ => g n ^ (1/(n:ℝ))) atTop) :
    ∃ a : ℝ, a ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ᶠ n in atTop, 0 < g n ∧ f n / g n ≤ C*a^n := by
  obtain ⟨s,h1,h2⟩ := exists_between hb
  have hs := hr.trans h1
  refine ⟨r/s,⟨div_pos hr hs,(div_lt_one hs).mpr h1⟩,?_⟩
  have hh : IsBoundedUnder (· ≥ ·) atTop (fun n : ℕ => g n ^ (1/(n:ℝ))) :=
    isBoundedUnder_of_eventually_ge (a:=0) (Eventually.of_forall fun n => rpow_nonneg (hn n) _)
  filter_upwards [eventually_lt_of_lt_liminf (h2.trans_le hl) hh,eventually_gt_atTop 0] with n he hn'
  have hg := (root_iff hs.le (hn n) hn').mp he
  have hp := (pow_pos hs n).trans hg
  rw [div_pow,←mul_div_assoc]
  exact ⟨hp,(div_le_div_of_nonneg_right (hu n) hp.le).trans
    (div_le_div_of_nonneg_left (mul_pos hC (pow_pos hr n)).le (pow_pos hs n) hg.le)⟩

theorem replacements {P Q : List ℝ} {B : ℝ} (h : 0 ≤ B + P.sum - Q.sum) :
    Q.sum - B ≤ P.sum := by linarith

variable [Fintype S] [Fintype A] [Fintype J]

theorem conditional_service (hp : M.paid) (h : M.zeroCost o q < b) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (X : Type) [Fintype X] (L : M.UnitLaw X) (i : X), L.mode i = o →
        ∀ strategy : ℕ → ℕ → X → A,
          b ≤ liminf (fun n : ℕ => L.chance 0 1 i strategy n ^ (1/(n:ℝ))) atTop →
          ∃ C a : ℝ, 0 < C ∧ a ∈ Set.Ioo (0:ℝ) 1 ∧ ∀ᶠ n in atTop,
            0 < L.chance 0 1 i strategy n ∧
            L.chance q ε i strategy n / L.chance 0 1 i strategy n ≤ C*a^n := by
  obtain ⟨ε,r,he,hr,hb,hh⟩ := forced hp h
  refine ⟨ε,he,fun X _ L i hi strategy hL => ?_⟩
  obtain ⟨C,hC,hu⟩ := hh _ L i hi
  obtain ⟨a,ha,hl⟩ := conditional_decay hC hr hb (hu strategy) (fun _ => chance_nn) hL
  exact ⟨C,a,hC,ha,hl⟩

theorem target (hs : P.supports) (hb : 0 ≤ b) (hh : b < M.zeroCost o 0) :
    ∃ l, b < P.rate 0 1 l := by
  by_contra! h
  have ht : P.scale 0 1 ≤ b := (P.supremum 0 1).2 (by
    rintro r (rfl|⟨l,rfl⟩)
    · exact hb
    exact h l)
  rw [Plant.balance_formula hs one_pos] at ht
  exact hh.not_ge ht

end RenewableSelfRevision.Supply.Menu
