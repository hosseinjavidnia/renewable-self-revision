import RenewableSelfRevision.Learning.Signs
import RenewableSelfRevision.Learning.Weighted

open Set Real Filter Topology

noncomputable section

namespace RenewableSelfRevision.Learning

variable {S : Type*} [Fintype S] {p : Rates} {β σ : ℝ} {L B B' J K : Fin 4 → ℝ → ℝ}

/-- The determinant test uses the same four rows as the urgency test. -/
theorem rank_two (hJ : leadingRows p 1 0 B J) (hK : leadingRows p 0 β B' K)
    (hb : β ≠ 0) : ∀ᶠ t in 𝓝[>] 0, J 2 t*K 3 t-J 3 t*K 2 t ≠ 0 := by
  have hh := (((hJ 2).2.mul (hK 3).2).sub ((hJ 3).2.mul (hK 2).2)).eventually
    (isOpen_ne.mem_nhds (show sensitivity p 1 0 2 * sensitivity p 0 β 3 -
      sensitivity p 1 0 3 * sensitivity p 0 β 2 ≠ 0 by simp [sensitivity,hb]))
  filter_upwards [hh] with t ht
  change J 2 t/t * (K 3 t/t) - J 3 t/t * (K 2 t/t) ≠ 0 at ht
  rw [div_mul_div_comm,div_mul_div_comm,← sub_div] at ht
  exact fun h => ht (by rw [h,zero_div])

def calibratedSigns (p : Rates) (σ : ℝ) (L J K : Fin 4 → ℝ → ℝ) :=
  ∀ᶠ t in 𝓝[>] 0, ∀ u > (0:ℝ),
    0 < gradient (weights u (active p L t)) (fun i => J i t) ∧
    0 < σ * gradient (weights u (active p L t)) (fun i => K i t)

theorem direct_generator (D : TwoDamage S p 1 0) (E : TwoDamage S p 0 1)
    (hu : Urgent p) (hW : largeCap p)
    (hw : ∀ i, ∀ᶠ t in 𝓝[>] 0, L i t ≤ baseline D i t ∧ baseline D i t - L i t ≤ t^2) :
    calibratedSigns p (-1) L (physicalRow D) (physicalRow E) := by
  exact signed_pair hu hW (β := 1) (σ := -1) (by norm_num) (four_rows D)
    (fun i => ⟨(four_rows D i).1,(four_rows E i).2⟩) hw

theorem counterexample_generator (D : TwoDamage S p 1 0) (hb : 0 < p.b1)
    (h : 8*p.b1/3 < p.W+2) :
    ∀ᶠ t in 𝓝[>] 0, ∀ u > (0:ℝ),
      gradient (weights u (coarse p)) (fun i => physicalRow D i t) < 0 :=
  uninformative_wrong_sign (four_rows D) hb h

theorem mixed_generator {q w s : ℝ}
    (D : TwoDamage S (switchRate p q) 1 0)
    (D' : TwoDamage S (switchRate p (-q)) 1 (-0))
    (E : TwoDamage S (switchRate p q) 0 s)
    (E' : TwoDamage S (switchRate p (-q)) 0 (-s))
    (hs : s = -1 ∨ s = 1) (hp : 1/2 < w)
    (hu : Urgent (switchRate p ((1-2*w)*q))) (hW : largeCap (switchRate p ((1-2*w)*q)))
    (hw : ∀ i, ∀ᶠ t in 𝓝[>] 0, L i t ≤ blend w (baseline D i t) (baseline D' i t) ∧
       blend w (baseline D i t) (baseline D' i t) - L i t ≤ t^2) :
    calibratedSigns (switchRate p ((1-2*w)*q)) s L
      (fun i t => blend w (physicalRow D i t) (physicalRow D' i t))
      (fun i t => blend w (physicalRow E i t) (physicalRow E' i t)) := by
  have hh := postmark_rows w D D'
  rw [show -(0:ℝ)*(2*w-1)=0 by ring] at hh
  exact signed_pair hu hW (β := -s*(2*w-1)) (σ := s) (by rcases hs with rfl|rfl <;> linarith)
    hh (fun i => ⟨(hh i).1,(postmark_rows w E E' i).2⟩) hw

end RenewableSelfRevision.Learning

