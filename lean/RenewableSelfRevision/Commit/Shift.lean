import RenewableSelfRevision.Commit.Wind
noncomputable section
namespace RenewableSelfRevision.Commit
open Filter Set Topology RenewableSelfRevision.Learning
open scoped RealInnerProductSpace Classical

open Act RenewableSelfRevision.Predictor
namespace Integrated
variable {R : Design} {D : Instruments} {n : ℕ} {δ : ℝ} {y : Board}

open RenewableSelfRevision.Latches NormedSpace
namespace Wind

variable {k d z : ℝ} {x : Rates}

theorem varies (hl : live x) (hz : 0 < z) :
    Trial.Near (primary z) (𝓝 x) (primary z x) ∧ Trial.Near (full z) (𝓝 x) (full z x) := by
  have ht (i : Fin 6) : Tendsto (fun u : Rates => u i) (𝓝 x) (𝓝 (x i)) :=
    (continuous_apply i).tendsto x
  have hp := Trial.vary (ht 0) (ht 1) (ht 2) (ht 3) (ht 4) (ht 5)
    (tendsto_const_nhds (x:=z)) (hl 0) (hl 1) (add_pos (hl 2) (hl 4))
      (add_pos (hl 3) (hl 4)) (add_pos (add_pos (hl 3) hz) (hl 4))
  have ha := repair_tendsto (ht 0) ((ht 5).const_add 1)
    (tendsto_const_nhds (x:=(1:ℝ))) (by linarith [hl 0,hl 5])
  have hb := repair_tendsto (tendsto_const_nhds (x:=(1:ℝ))) (ht 5) (ht 0)
    (by linarith [hl 5])
  exact ⟨hp,hp.mh,hp.ml,hp.good,hp.bad,(ha.mul (hb.pow 10)).mul hp.pre,hp.old,
    hp.turn,hp.wait,hp.current,hp.after⟩

theorem around {I : Type} [Finite I] {u : I → Rates → ℝ} {r : ℝ}
    (h : ∀ i, Tendsto (u i) (𝓝 x) (𝓝 (u i x))) (hr : 0 < r) :
    ∀ᶠ y in 𝓝 x, ∀ i, |u i y-u i x| < r := by
  rw [Filter.eventually_all]
  intro i
  exact ((h i).sub_const _).abs.eventually (gt_mem_nhds (by simpa using hr))

def localLaw (R : Design) (k d : ℝ) (x : Rates) :=
  live x ∧ 1 < x 2 ∧ 1 < x 3 ∧ (full R.z x).passes ∧
  (∀ i, |probe bed x R.t R.h i-Axis.truth bed d R.t R.h i| < R.r/2) ∧
  (∀ i, |guard x (Anchor.perturb R.signStep i) -
    Anchor.intact (Real.exp (-(d*2))) (Anchor.perturb R.signStep i)| < R.gap/2) ∧
  (∀ i, |(primary R.z x).afterReport i -
    (primary R.z (center k d)).afterReport i| < R.risk/2)

theorem neighborhood (hk : 0 < k) (hd : 0 < d) (hz : 0 < R.z)
    (h : Test R d (primary R.z (center k d))) (hp : (full R.z (center k d)).passes) :
    ∀ᶠ x in 𝓝 (center k d), localLaw R k d x := by
  let c := center k d
  have hl : live c := by intro i; fin_cases i <;>simp [c,center,hk,hd]
  have hz' : (0:ℝ) < R.z := by exact_mod_cast hz
  obtain ⟨ha,hb⟩ := varies hl hz'
  have hu : ∀ᶠ x in 𝓝 c, live x := by
    unfold live;rw [Filter.eventually_all]
    intro i;exact ((continuous_apply i).tendsto c).eventually (lt_mem_nhds (hl i))
  have hw (i : Fin 6) (hi : 1 < c i) : ∀ᶠ x in 𝓝 c, 1 < x i :=
    ((continuous_apply i).tendsto c).eventually (lt_mem_nhds hi)
  have he (i : Anchor.Query) :
      Tendsto (fun x => guard x (Anchor.perturb R.signStep i)) (𝓝 c)
        (𝓝 (guard c (Anchor.perturb R.signStep i))) := by
    have hh := h.focus.1
    have hr : -(1/2:ℝ) ≤ Anchor.perturb R.signStep i := by
      cases i <;>simp [Anchor.perturb] <;>linarith [hh.1,hh.2]
    have ht (i : Fin 6) : Tendsto (fun u : Rates => u i) (𝓝 c) (𝓝 (c i)) :=
      (continuous_apply i).tendsto c
    exact ((ht 5).mul_const 2).neg.rexp.mul
      (repair_tendsto ((ht 2).add_const _) (ht 4) tendsto_const_nhds
        (by linarith [show c 2 = 50 by rfl,hl 4]))
  have hu' := Trial.admissible (hl 0) (hl 1) (hl 2) (hl 3) (hl 4) (hl 5) hz'
  have hf (i : Act) : Tendsto (fun x => (primary R.z x).afterReport i) (𝓝 c)
      (𝓝 ((primary R.z c).afterReport i)) :=
    (ha.phase true _).div ((ha.prefix true true).add (ha.prefix false true))
      hu'.positiveReport.ne'
  filter_upwards [hu,hw 2 (by change (1:ℝ) < 50;norm_num),
    hw 3 (by change (1:ℝ) < 5;norm_num),hb.stable hp,
    around (u:=fun i x => probe bed x R.t R.h i)
      (fun i => (drift bed _ _ i).tendsto c)
      (half_pos (show (0:ℝ) < R.r by exact_mod_cast h.units.2.2)),
    around (u:=fun i x => guard x (Anchor.perturb R.signStep i)) he
      (half_pos (show (0:ℝ) < R.gap by exact_mod_cast h.focus.2.2.1)),
    around (u:=fun i x => (primary R.z x).afterReport i) hf
      (half_pos (show (0:ℝ) < R.risk by exact_mod_cast h.accuracy.1))]
    with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  refine ⟨h₁,h₂,h₃,h₄,fun i => ?_,fun i => ?_,h₇⟩
  · rw [←standard bed k];exact h₅ i
  have hh := h.focus.1
  have hs : |Anchor.perturb R.signStep i| ≤ 1/2 := by
    cases i <;>simp [Anchor.perturb,abs_of_pos hh.1] <;>linarith [hh.2]
  rw [Anchor.intact,Anchor.near hs]
  exact h₆ i

end Wind
end Integrated
end RenewableSelfRevision.Commit
