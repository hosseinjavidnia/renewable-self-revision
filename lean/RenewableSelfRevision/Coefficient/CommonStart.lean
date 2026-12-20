import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Topology.Semicontinuous
import Mathlib.Tactic.Linarith

/-!
# A common starting section for all residual prices

The minimax inequality needed by the readiness argument only needs compactness on the
start side. We prove it by finite-dimensional separation, Jensen and compactness.
-/

namespace RenewableSelfRevision.Coefficient

section Weights

variable {ι : Type*} [Fintype ι]

/-- A missing constant vector above a closed downward convex set gives a strict
separator whose coefficients are nonnegative and sum to one. -/
theorem simplex_separator {S : Set (ι → ℝ)} (hS : S.Nonempty) (hclosed : IsClosed S)
    (hcv : Convex ℝ S) (hdown : ∀ u ∈ S, ∀ v, v ≤ u → v ∈ S)
    {c : ℝ} (hc : (fun _ => c) ∉ S) :
    ∃ α : ι → ℝ, (∀ i, 0 ≤ α i) ∧ (∑ i, α i) = 1 ∧
      ∀ u ∈ S, (∑ i, α i * u i) < c := by
  classical
  obtain ⟨L, a, hL, ha⟩ := geometric_hahn_banach_closed_point hcv hclosed hc
  obtain ⟨u, hu⟩ := hS
  let e (i : ι) : ι → ℝ := Pi.single i (1 : ℝ)
  let β (i : ι) := L (e i)
  have he (v : ι → ℝ) : L v = ∑ i, β i * v i := by
    have hexp : ∑ i, v i • e i = v := by
      convert Finset.univ_sum_single v using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      ext j
      simp [e, Pi.single_apply, mul_ite]
    conv_lhs => rw [← hexp, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hn (i : ι) : 0 ≤ β i := by
    by_contra! h
    let t := (L u - a) / β i
    have ht : 0 < t := div_pos_of_neg_of_neg (sub_neg.mpr (hL u hu)) h
    have hle : u - t • e i ≤ u := by
      intro j
      apply sub_le_self
      change 0 ≤ t * e i j
      refine mul_nonneg ht.le ?_
      by_cases hj : j = i <;> simp [e, hj]
    have hlt := hL _ (hdown _ hu _ hle)
    rw [map_sub, map_smul, smul_eq_mul, show t * L (e i) = L u - a from
      div_mul_cancel₀ _ h.ne] at hlt
    linarith
  let b := ∑ i, β i
  have hec : L (fun _ => c) = b * c := by rw [he, ← Finset.sum_mul]
  have hb : 0 < b := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hn i) ?_
    intro hzero
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn i).mp hzero.symm
    have hu0 : L u = 0 := by
      rw [he]
      exact Finset.sum_eq_zero fun j hj => by rw [hz j hj, zero_mul]
    have hc0 : L (fun _ => c) = 0 := by rw [hec, ← hzero, zero_mul]
    exact (hL u hu).not_ge (hu0.trans hc0.symm ▸ ha.le)
  refine ⟨fun i => β i / b, fun i => div_nonneg (hn i) hb.le, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hb.ne'
  · intro v hv
    have hbound := (hL v hv).trans ha
    rw [hec, mul_comm b, he] at hbound
    have hw := (div_lt_iff₀ hb).mpr hbound
    rw [Finset.sum_div] at hw
    simpa only [div_mul_eq_mul_div] using hw

end Weights


section Minimax

variable {X V : Type*} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup V] [Module ℝ V]
  {D : Set X} {f : X → V → ℝ} {c : ℝ}

/-- The finite-parameter part of the common-section argument. -/
theorem common_start_finite {ι : Type*} [Fintype ι] (z : ι → V)
    (hD : IsCompact D) (hs : ∀ v, UpperSemicontinuous fun x : D => f x.val v)
    (hc : ∀ v, ConcaveOn ℝ D (fun x => f x v))
    (hv : ∀ x ∈ D, ConvexOn ℝ Set.univ (f x))
    (h : ∀ v, ∃ x ∈ D, c ≤ f x v) :
    ∃ x ∈ D, ∀ i, c ≤ f x (z i) := by
  let S : Set (ι → ℝ) := {u | ∃ x ∈ D, ∀ i, u i ≤ f x (z i)}
  have hclosed : IsClosed S := by
    letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
    let T : Set (D × (ι → ℝ)) := ⋂ i, {p | p.2 i ≤ f p.1.val (z i)}
    have ht : IsClosed T := by
      apply isClosed_iInter
      intro i
      exact (hs (z i)).IsClosed_hypograph.preimage
        (show Continuous (fun p : D × (ι → ℝ) => (p.1, p.2 i)) from
         continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    have he : S = Prod.snd '' T := by
      ext u
      constructor
      · rintro ⟨x, hx, hu⟩
        exact ⟨(⟨x, hx⟩, u), Set.mem_iInter.mpr hu, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.1.val, p.1.property, Set.mem_iInter.mp hp⟩
    rw [he]
    exact isClosedMap_snd_of_compactSpace T ht
  have hcv : Convex ℝ S := by
    rintro u ⟨x, hx, hu⟩ v ⟨y, hy, hv'⟩ a b ha hb hab
    refine ⟨a • x + b • y, (hc 0).1 hx hy ha hb hab, fun i => ?_⟩
    exact (add_le_add (smul_le_smul_of_nonneg_left (hu i) ha)
      (smul_le_smul_of_nonneg_left (hv' i) hb)).trans ((hc (z i)).2 hx hy ha hb hab)
  have hdown : ∀ u ∈ S, ∀ v, v ≤ u → v ∈ S := by
    rintro u ⟨x, hx, hu⟩ v hvu
    exact ⟨x, hx, fun i => (hvu i).trans (hu i)⟩
  have hsne : S.Nonempty := by
    obtain ⟨x, hx, _⟩ := h 0
    exact ⟨fun i => f x (z i), x, hx, fun _ => le_rfl⟩
  change (fun _ => c) ∈ S
  by_contra hn
  obtain ⟨α, ha, hsum, hsep⟩ := simplex_separator hsne hclosed hcv hdown hn
  obtain ⟨x, hx, hc'⟩ := h (∑ i, α i • z i)
  have hj := (hv x hx).map_sum_le (fun i _ => ha i) hsum (p := z)
    (fun _ _ => Set.mem_univ _)
  exact (hsep (fun i => f x (z i)) ⟨x, hx, fun _ => le_rfl⟩).not_ge (hc'.trans hj)

/-- A single initial section works for every price. The price space need not be compact.
The function f represents the finite log moment on the enlarged, interior start set. -/
theorem common_start (hD : IsCompact D)
    (hs : ∀ v, UpperSemicontinuous fun x : D => f x.val v)
    (hc : ∀ v, ConcaveOn ℝ D (fun x => f x v))
    (hv : ∀ x ∈ D, ConvexOn ℝ Set.univ (f x))
    (h : ∀ v, ∃ x ∈ D, c ≤ f x v) :
    ∃ x ∈ D, ∀ v, c ≤ f x v := by
  letI : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let T (v : V) := {x : D | c ≤ f x.val v}
  have ht (v : V) : IsClosed (T v) := (hs v).isClosed_preimage c
  have hf (s : Finset V) : (Set.univ ∩ ⋂ v ∈ s, T v).Nonempty := by
    obtain ⟨x, hx, hx'⟩ := common_start_finite (fun i : s => i.val) hD hs hc hv h
    exact ⟨⟨x, hx⟩, Set.mem_univ _, Set.mem_iInter₂.mpr fun v hvs => hx' ⟨v, hvs⟩⟩
  obtain ⟨x, _, hx⟩ := isCompact_univ.inter_iInter_nonempty T ht hf
  exact ⟨x.val, x.property, Set.mem_iInter.mp hx⟩

end Minimax

end RenewableSelfRevision.Coefficient
