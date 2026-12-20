import RenewableSelfRevision.Ground.Steps
import Mathlib.Analysis.Convex.Measure

noncomputable section
namespace RenewableSelfRevision.Ground
open RenewableSelfRevision.Energy Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Classical

variable {ι : Type*} [Fintype ι] {v : ι → ℝ} {G : Set (ι → ℝ)} {γ : ℝ}
  {f g : Trial G} {x y : Space ι} {d e : ι → Space ι}

variable {U : (ι → ℝ) → ℝ}

omit [Fintype ι] in
theorem segment_min (hc : Convex ℝ G) (hu : Continuous U)
    (hp : ∀ a ∈ interior G, 0 < U a) {a z : ι → ℝ}
    (ha : a ∈ interior G) (hz : a+z ∈ interior G) :
    ∃ b : ℝ, 0 < b ∧ ∀ n k : ℕ, k ≤ n+1 → b ≤ U (a+walk z n k) := by
  let V := fun t : ℝ => a + t • z
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : V t ∈ interior G := by
    have hh := hc.interior ha hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    rw [sub_smul,one_smul,smul_add,← add_assoc,sub_add_cancel] at hh
    exact hh
  have hv : Continuous V := by unfold V; fun_prop
  obtain ⟨t,ht,ht'⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (hu.comp hv).continuousOn
  refine ⟨U (V t),hp _ (hm t ht),fun n k hk => ?_⟩
  rw [walk,part,smul_smul]
  apply ht'
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (mesh_pos n).le,?_⟩
  rw [mesh,mul_one_div,div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast hk

theorem jump_iff {p q : Prop} [Decidable p] [Decidable q] {u v b : ℝ}
    (hb : 0 < b) (hu : b ≤ u) (hv : b ≤ v)
    (h : ((if q then v else 0) - (if p then u else 0))^2 < b^2) :
    p ↔ q := by
  constructor
  · intro hp
    by_contra hq
    rw [if_neg hq,if_pos hp,zero_sub,neg_sq] at h
    exact h.not_ge (pow_le_pow_left₀ hb.le hu _)
  · intro hq
    by_contra hp
    rw [if_neg hp,if_pos hq,sub_zero] at h
    exact h.not_ge (pow_le_pow_left₀ hb.le hv _)

theorem invariant (hv : ∀ i, 0 < v i) (hf : Lowest v f)
    (hc : Convex ℝ G) (hq : ∀ a ∈ G, 0 ≤ a)
    (hg : ⇑g.amp =ᵐ[volume] U) (hu : Continuous U)
    (hp : ∀ a ∈ interior G, 0 < U a) (z : ι → ℝ) (hz : 0 ≤ z) :
    ∀ᵐ a ∂volume, a ∈ interior G → a+z ∈ interior G →
        (f.amp a = 0 ↔ f.amp (a+z) = 0) := by
  obtain ⟨C,_,hb⟩ := cut_move hv hf g
  let W := fun a => if f.amp a = 0 then U a else 0
  have he : ⇑(zeroCut f g) =ᵐ[volume] W := by
    filter_upwards [mask_ae (null_meas f) g.amp,hg] with a hm he
    rw [zeroCut,hm]
    simp only [nullSet,indicator,mem_setOf_eq,he,W]
  filter_upwards [pathCost_small he hz hb] with a ha
  intro hi hj
  obtain ⟨b,hb,hb'⟩ := segment_min hc hu hp hi hj
  obtain ⟨n,hn⟩ := ha (hq a (interior_subset hi)) b hb
  have hh (k : ℕ) (hk : k ≤ n+1) : f.amp a = 0 ↔ f.amp (a+walk z n k) = 0 := by
    induction k with
    | zero => simp [walk]
    | succ k ih =>
      exact (ih (by omega)).trans
        (jump_iff hb (hb' n k (by omega)) (hb' n (k+1) hk) (hn k (by omega)))
  simpa only [walk_last] using hh (n+1) le_rfl

end RenewableSelfRevision.Ground

