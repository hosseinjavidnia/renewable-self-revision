import RenewableSelfRevision.Duration.Short
import RenewableSelfRevision.Lower.Support

/-! A zero driving variance makes all positive-probability corrected
increments vanish. A fixed amount of initial stock then works forever. -/
noncomputable section
namespace RenewableSelfRevision.Duration
open Markov Markov.Law Reserve Filter Topology
open scoped Classical
variable {S A : Type*} [Fintype S] [Fintype A]
  (Q : Law S A) (o : S) (L : S → A → List ℝ)
  {h : ℝ → ℕ} {i : S} {w : List A}

theorem driver_zero (hv : variance Q o L = 0) : Lower.lawMap Q o (net L) = 0 := by
  let D := Lower.lawMap Q o (net L)
  rw [variance,Wiener.energy_real] at hv
  have he (k : S × A) : D (Pi.single k 1) = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg _)).mp hv k (Finset.mem_univ _))
  apply ContinuousLinearMap.ext
  intro z
  have hz : z = ∑ j : S × A, z j • (Pi.single j 1 : S × A → ℝ) := by
    ext k
    simp [Finset.sum_apply,Pi.single_apply]
  change D z = 0
  rw [hz,map_sum]
  exact Finset.sum_eq_zero (fun k _ => by rw [map_smul,he,smul_zero])

theorem corrected_zero (hv : variance Q o L = 0) (hw : Q.admissible i w) :
    Q.accumulated (Q.correct o (net L)) i w = 0 := by
  obtain ⟨z,hz⟩ := Lower.driver_path Q o (Q.correct o (net L)) hw
  change Lower.lawMap Q o (net L) z = _ at hz
  rw [driver_zero Q o L hv] at hz
  exact hz.symm

theorem bounded_stock (hv : variance Q o L = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ B : ℝ, 0 ≤ B → ∀ x : ℝ, 0 ≤ x → D ≤ B-B*x →
      ∀ n : ℕ, ∀ i, prob Q L B x n i = 1 := by
  obtain ⟨D,hD,hf⟩ := correction_stock Q o L
  refine ⟨D,hD,?_⟩
  intro B hB x hx hd n i
  rw [prob,probability,← Q.expect_const n i (1:ℝ)]
  apply Q.expect_congr
  intro w _ hw
  have h : fundedFrom Q L B x i w := by
    refine hf (δ:=1-x) (r:=0) hB ⟨hx,by linarith⟩ (by linarith) ?_
    intro k
    have hp := ((Q.admissible_append i (w.take k) (w.drop k)).mp
      (by rw [List.take_append_drop]; exact hw)).1
    rw [partialSum,corrected_zero Q o L hv hp,abs_zero]
  simp [h,expect_const]

theorem degenerate (hv : variance Q o L = 0) : Reliable Q L h := by
  obtain ⟨D,_,hf⟩ := bounded_stock Q o L hv
  intro δ hδ θ hθ
  filter_upwards [eventually_ge_atTop (0:ℝ),eventually_ge_atTop (D/δ)] with B hB hd x hx i
  have he : D ≤ B-B*x := by
    linarith [(div_le_iff₀ hδ).mp hd,mul_le_mul_of_nonneg_left hx.2 hB]
  rw [hf B hB x hx.1 he]
  exact hθ

end RenewableSelfRevision.Duration
