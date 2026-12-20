import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-! S12.18. Separate the compact image from the closed upper orthant.
The separator need not be strictly positive on every site. -/
noncomputable section
namespace RenewableSelfRevision.HistoricalCore.Flux
open Set Matrix
open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J] (A : Matrix I J ℝ)
  {F : Set (J → ℝ)} {d : I → ℝ}

def support (F : Set (J → ℝ)) (y : I → ℝ) :=
  sSup ((fun v => y ⬝ᵥ (A *ᵥ v)) '' F)

theorem dual (hf : IsCompact F) (hn : F.Nonempty) (hc : Convex ℝ F) :
    (∃ v ∈ F, d ≤ A *ᵥ v) ↔ ∀ y : I → ℝ, 0 ≤ y → y ⬝ᵥ d ≤ support A F y := by
  constructor
  · rintro ⟨v,hv,hd⟩ y hy
    have hu : Continuous (fun x => y ⬝ᵥ (A *ᵥ x)) := by
      simp only [dotProduct]
      fun_prop
    refine le_trans ?_ (le_csSup (hf.image hu).bddAbove (mem_image_of_mem _ hv))
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hd i) (hy i))
  intro h
  by_contra ht
  have hd : Disjoint (A.mulVecLin '' F) (Ici d) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v,hv,rfl⟩ hv'
    exact ht ⟨v,hv,hv'⟩
  obtain ⟨L,u,w,hlo,hw,hhi⟩ :=
    geometric_hahn_banach_compact_closed (hc.linear_image A.mulVecLin)
      (hf.image A.mulVecLin.continuous_of_finiteDimensional)
      (convex_Ici d) isClosed_Ici hd
  let e := fun i j : I => if j=i then (1:ℝ) else 0
  let y := fun i => L (e i)
  have he (v : I → ℝ) : y ⬝ᵥ v = L v := by
    rw [dotProduct_comm]
    have hv : ∑ i, v i • e i = v := by
      ext i
      simp [Finset.sum_apply,e]
    have hl := congrArg L hv
    rw [map_sum] at hl
    simpa only [map_smul,smul_eq_mul] using hl
  have hl := hhi d (mem_Ici.mpr le_rfl)
  have hnn : 0 ≤ y := by
    intro i
    change 0 ≤ L (e i)
    by_contra! hi
    have hpos : 0 < (L d - w) / -L (e i) :=
      div_pos (sub_pos.mpr hl) (neg_pos.mpr hi)
    have hbase : 0 ≤ e i := by
      intro j
      change 0 ≤ if _ then (1:ℝ) else 0
      split <;> simp
    have ht' := hhi _ (show d + ((L d - w) / -L (e i)) • e i ∈ Ici d from
      le_add_of_nonneg_right (smul_nonneg hpos.le hbase))
    rw [map_add,map_smul,smul_eq_mul,div_neg,neg_mul,div_mul_cancel₀ _ hi.ne] at ht'
    linarith
  have hub : support A F y ≤ u := by
    apply csSup_le (hn.image _)
    rintro _ ⟨v,hv,rfl⟩
    simp only [he]
    exact (hlo _ (mem_image_of_mem _ hv)).le
  have hd' := h y hnn
  rw [he] at hd'
  linarith

theorem box (y : I → ℝ) (u : J → ℝ) (hu : 0 ≤ u) :
    support A (Icc 0 u) y = ∑ j, u j * max ((Aᵀ *ᵥ y) j) 0 := by
  let z := Aᵀ *ᵥ y
  let v := fun j => if 0 ≤ z j then u j else 0
  have hs : v ∈ Icc 0 u := by
    constructor <;> intro i <;> dsimp only [v,Pi.zero_apply] <;> split <;> first | exact hu i | exact le_rfl
  have hg (w : J → ℝ) : y ⬝ᵥ (A *ᵥ w) = ∑ j, w j * z j := by
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,dotProduct_comm]
    rfl
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨v,hs,?_⟩
    simp only [hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    change v j * z j = u j * max (z j) 0
    by_cases h : 0 ≤ z j
    · simp [v,h]
    · simp [v,h,max_eq_right (not_le.mp h).le]
  rintro _ ⟨w,hw,rfl⟩
  simp only [hg]
  refine Finset.sum_le_sum (fun j _ => ?_)
  exact (mul_le_mul_of_nonneg_left (le_max_left (z j) 0) (hw.1 j)).trans
    (mul_le_mul_of_nonneg_right (hw.2 j) (le_max_right _ _))

end RenewableSelfRevision.HistoricalCore.Flux
