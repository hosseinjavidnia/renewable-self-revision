import RenewableSelfRevision.Latches.Cross
noncomputable section
namespace RenewableSelfRevision.Latches
open Filter Set Topology RenewableSelfRevision.Learning
variable {S : Type*} [Fintype S] {p : Rates} {α β C t M : ℝ}

def fits (D : TwoDamage S p α β) (M : ℝ) :=
  ‖D.Q‖ ≤ M ∧ ‖D.R‖ ≤ M ∧ ∀ i, ‖D.v i‖ ≤ M

theorem read_bound (D : TwoDamage S p α β) (i : Fin 4) :
    ‖readMargin D i‖ ≤ ‖D.v i‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖x (D.v i) D.x‖ ≤ _
  rw [mul_comm]
  exact (norm_le_pi_norm ..).trans (x.le_opNorm _)

def rows (p : Rates) (α β C t : ℝ) (B J : Fin 4 → ℝ) :=
  ∀ i, |B i - start p i + t * decline p i| ≤ C*t^2 ∧
    |J i - t * sensitivity p α β i| ≤ C*t^2

theorem physical (S : Type*) [Fintype S] (hM : 0 < M) :
    ∃ C > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ {p : Rates} {α β : ℝ}
      (D : TwoDamage S p α β), fits D M →
      rows p α β C t (fun i => baseline D i t) (fun i => physicalRow D i t) := by
  obtain ⟨C,hC,h⟩ := uniform (Gen S) hM
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t ht
  intro p α β D hd i
  have ha := ht (readMargin D i) D.Q D.R
    ((read_bound D i).trans (hd.2.2 i)) hd.1 hd.2.1
  rwa [initial_generator,initial_direction,initial_eval,mul_neg,sub_neg_eq_add] at ha

theorem convex_error {x y a b w e : ℝ} (hw : w ∈ Icc (0:ℝ) 1)
    (hx : |x-a| ≤ e) (hy : |y-b| ≤ e) : |blend w x y - blend w a b| ≤ e := by
  have h0 := sub_nonneg.mpr hw.2
  rw [abs_le] at hx hy ⊢
  unfold blend
  constructor <;> linarith [mul_le_mul_of_nonneg_left hx.1 h0,mul_le_mul_of_nonneg_left hx.2 h0,
    mul_le_mul_of_nonneg_left hy.1 hw.1,mul_le_mul_of_nonneg_left hy.2 hw.1]

theorem mixed {q w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) {X Y J K : Fin 4 → ℝ}
    (hx : rows (switchRate p q) α β C t X J)
    (hy : rows (switchRate p (-q)) α (-β) C t Y K) :
    rows (switchRate p ((1-2*w)*q)) α (-β*(2*w-1)) C t
      (fun i => blend w (X i) (Y i)) (fun i => blend w (J i) (K i)) := by
  intro i
  constructor
  · have hh := convex_error hw
      (show |X i - (start p i-t*decline (switchRate p q) i)| ≤ C*t^2 by
        rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact (hx i).1)
      (show |Y i - (start p i-t*decline (switchRate p (-q)) i)| ≤ C*t^2 by
        rw [sub_sub_eq_add_sub,add_sub_right_comm]; exact (hy i).1)
    rw [←blend_decline]
    change |blend w (X i) (Y i) - start p i + _| ≤ _
    convert hh using 2
    unfold blend
    ring
  · have hh := convex_error hw (hx i).2 (hy i).2
    rw [←blend_sensitivity]
    convert hh using 2
    unfold blend
    ring

theorem weighted (ht : 0 ≤ C) {J w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i,w i ≤ 1) (hj : ∀ i, |J i - t * sensitivity p α β i| ≤ C*t^2) :
    |gradient w J - t*gradient w (sensitivity p α β)| ≤ C*t^2 := by
  have hh := weighted_error w _ J _ hw hj
  rw [←Finset.sum_mul] at hh
  have he : gradient w (fun i => t * sensitivity p α β i) =
      t * gradient w (sensitivity p α β) := by
    rw [gradient,gradient,mul_neg,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he] at hh
  exact hh.trans (mul_le_of_le_one_left (by positivity) h1)

end RenewableSelfRevision.Latches
