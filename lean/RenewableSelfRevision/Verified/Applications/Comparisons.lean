import RenewableSelfRevision.HistoricalInformation.Comparison
import RenewableSelfRevision.HistoricalCore.S012_012_014
import RenewableSelfRevision.HistoricalInformation.Clock

noncomputable section
namespace RenewableSelfRevision.Applications
open HistoricalInformation HistoricalCore MeasureTheory Set
open scoped Classical

/-- 55.23. A single finite menu of calibrated rational lotteries can be
chosen before writing memory or selecting the controller. Q indexes the
full tuple (horizon, connected focal query, word, event). -/
theorem finite_comparison {H M Q : Type*} (v : H → Q → ℝ)
    {V : Set ℝ} (hV : V.Finite) (hv : ∀ h q, v h q ∈ V)
    (hu : ∀ x ∈ V, x ∈ Icc (0:ℝ) 1) :
    ∃ R : Set ℚ, R.Finite ∧ (∀ r ∈ R, (r:ℝ) ∈ Ioo (0:ℝ) 1) ∧
      ∀ (m : H → M) (d : M → Q → ℚ → Bool),
      (∀ h q, ∀ r ∈ R, (v h q < r → d (m h) q r = false) ∧
         ((r:ℝ) < v h q → d (m h) q r = true)) →
       ∃ read : M → Q → ℝ, ∀ h, read (m h) = v h := by
  let P := {z : ℝ × ℝ | z.1 ∈ V ∧ z.2 ∈ V ∧ z.1 < z.2}
  have hf : P.Finite := (hV.prod hV).subset (fun _ hz => ⟨hz.1,hz.2.1⟩)
  have pick (z : P) := exists_rat_btwn z.property.2.2
  choose r hr using pick
  letI : Finite P := hf
  refine ⟨range r, finite_range r,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact ⟨lt_of_le_of_lt (hu _ z.property.1).1 (hr z).1,
      lt_of_lt_of_le (hr z).2 (hu _ z.property.2.1).2⟩
  · intro m d hd
    refine exact_decode (range r) ?_ d hd
    intro x y q h
    let z : P := ⟨(v x q,v y q),hv x q,hv y q,h⟩
    exact ⟨r z,mem_range_self _,hr z⟩

/-- 54.13. An unlabelled input with an involution exchanging its exact
two eligible outputs contradicts single-valued equivariance. -/
theorem no_single {X Y : Type*} (swapX : X → X) (swapY : Y → Y)
    (x : X) (left right : Y) (ne : left ≠ right) (fixed : swapX x = x)
    (hl : swapY left = right) (hr : swapY right = left) :
    ¬ ∃ choose : X → Y, (choose x = left ∨ choose x = right) ∧
        ∀ z, choose (swapX z) = swapY (choose z) := by
  rintro ⟨choose,hc,he⟩
  exact Atlas.twins swapY ne hl hr _ hc ((he x).symm.trans (congrArg choose fixed))

/-- 58.23. Both preservation conditions are explicitly separate. -/
theorem temporal {kx ky dx dy tx ty : ℝ} (h : 0 < tx)
    (hx : dx = kx*tx) (hy : dy = ky*ty) (ht : tx = ty) (hd : dx = dy) :
    kx = ky := by
  exact same_scale h (hx.symm.trans (hd.trans (hy.trans (congrArg (ky * ·) ht.symm))))

end RenewableSelfRevision.Applications
