import RenewableSelfRevision.JumpAudit.Corridor
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical
open Real
variable {X : Type*} {q : X → X → ℝ} {a : X → ℝ}
    {B D : Set X} {x y : X} {r : List ℝ} {u T : ℝ} {P : X → ℝ → ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} {τ : Ω → ℝ} {Z : Ω → ℕ → X}

/-- Every finite hit has a finite pre-failure trace. A halted trace may
be padded by holding its last index. -/
structure Steps (μ : Measure Ω) (Z : Ω → ℕ → X) (x : X) (A : Set Ω)
    (q : X → X → ℝ) (B D : Set X) : Prop where
  start : ∀ᵐ w ∂μ, Z w 0 = x
  finite : ∀ᵐ w ∂μ, w ∈ A → ∃ n, Z w n ∈ B ∧ ∀ j ≤ n, Z w j ∉ D
  absent : ∀ n : ℕ, ∀ i j, i ≠ j → q i j ≤ 0 →
    μ {w | Z w n = i ∧ Z w (n+1) = j} = 0

namespace Steps
variable [Countable X] (H : Steps μ Z x A q B D)
include H

theorem allowed : ∀ᵐ w ∂μ, ∀ n, Z w n ≠ Z w (n+1) → 0 < q (Z w n) (Z w (n+1)) := by
  have hh (n : ℕ) (i j : X) :
      ∀ᵐ w ∂μ, Z w n = i → Z w (n+1) = j → i ≠ j → 0 < q i j := by
    by_cases h : i ≠ j ∧ q i j ≤ 0
    · rw [ae_iff]
      apply measure_mono_null _ (H.absent n i j h.1 h.2)
      intro w hw
      exact ⟨by by_contra hb; exact hw fun h => False.elim (hb h),
        by by_contra hb; exact hw fun _ h => False.elim (hb h)⟩
    exact Eventually.of_forall fun _ _ _ hij => lt_of_not_ge (fun hn => h ⟨hij,hn⟩)
  filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr
    (fun i => ae_all_iff.mpr (hh n i)))] with w hw
  exact fun n => hw n _ _ rfl rfl

theorem reach (h : 0 < μ A) :
    (B ∩ ⋃ n, closureAt q D x n).Nonempty := by
  by_contra hn
  apply h.ne'
  have he : ∀ᵐ w ∂μ, w ∉ A := by
    filter_upwards [H.allowed,H.start,H.finite] with w ha hs hf
    intro hw
    obtain ⟨n,hb,hd⟩ := hf hw
    apply hn
    refine ⟨Z w n,hb,walk.mpr ?_⟩
    clear hb
    induction n with
    | zero => rw [hs]
    | succ n ih =>
      have hr := ih fun j h => hd j (by omega)
      by_cases hj : Z w n = Z w (n+1)
      · rwa [←hj]
      exact .tail hr ⟨ha n hj,hd _ le_rfl⟩
  simpa only [not_not,setOf_mem_eq] using ae_iff.mp he

theorem criterion [IsFiniteMeasure μ] (hx : x ∉ D)
    (hr : Race q a B D P) (hs : ∀ t, 0 < t → P x t ≤ μ.real A) :
    0 < μ A ↔ (B ∩ ⋃ n, closureAt q D x n).Nonempty := by
  refine ⟨H.reach,?_⟩
  rintro ⟨y,hy,hw⟩
  have he := (reached_positive hr hx hy hw one_pos).trans_le (hs _ one_pos)
  exact pos_of_ne_zero fun hh => he.ne' (by simp [measureReal_def,hh])

theorem face {S : Set X} (hx : x ∈ S) (hd : Disjoint S B)
    (hc : ∀ i ∈ S, ∀ j, j ∉ S → q i j ≤ 0) : μ A = 0 := by
  by_contra hh
  obtain ⟨y,hy,hw⟩ := H.reach (pos_of_ne_zero hh)
  have he := cut (link q D) S (fun i hi j h =>
    Classical.byContradiction fun hn => h.1.not_ge (hc i hi j hn)) x hx y (walk.mp hw)
  exact disjoint_left.mp hd he hy
end Steps
end RenewableSelfRevision.JumpAudit
