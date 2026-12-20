import RenewableSelfRevision.EntranceAudit.Face
noncomputable section
namespace RenewableSelfRevision.JumpAudit
open HistoricalDynamics MeasureTheory Set Filter Topology
open scoped ENNReal Classical

namespace Escape
abbrev Path := ℕ → ℕ
def tail (w : Path) (n : ℕ) := w (n+1)
def zeroBy (k : ℕ) := {w : Path | ∃ n ≤ k, w n = 0}
def ever := ⋃ k, zeroBy k

theorem seen (k : ℕ) : MeasurableSet (zeroBy k) := by
  rw [zeroBy,show {w : Path | ∃ n ≤ k, w n = 0} =
    ⋃ n ≤ k, {w : Path | w n = 0} by ext w; simp]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
    (measurableSet_singleton 0).preimage (measurable_pi_apply n)

theorem later : Monotone zeroBy :=
  fun _ _ h _ ⟨i,hi,hx⟩ => ⟨i,hi.trans h,hx⟩

/-- Embedded path law after the first jump. Holding times play no role
in the order of the visited indices. -/
structure Walk where
  up : ℝ
  down : ℝ
  pos : 0 < down
  bias : down < up
  law : ℕ → Measure Path
  prob : ∀ i, IsProbabilityMeasure (law i)
  start : ∀ i, ∀ᵐ w ∂law i, w 0 = i
  step : ∀ i A, MeasurableSet A →
    (up+down)*(law (i+1)).real (tail ⁻¹' A) =
      up*(law (i+2)).real A + down*(law i).real A

attribute [instance] Walk.prob
namespace Walk
variable (W : Walk)

def r := W.down/W.up
theorem hu : 0 < W.up := W.pos.trans W.bias
theorem positive : 0 < W.r := div_pos W.pos W.hu
theorem strict : W.r < 1 := (div_lt_one W.hu).mpr W.bias

theorem zero {A : Set Path} (h : zeroBy 0 ⊆ A) : (W.law 0).real A = 1 := by
  have he : A =ᵐ[W.law 0] univ :=
    (W.start 0).mono fun w hw => propext ⟨fun _ => mem_univ w, fun _ => h ⟨0,le_rfl,hw⟩⟩
  simp [measureReal_congr he]

theorem recurrence (i k : ℕ) :
    (1+W.r)*(W.law (i+1)).real (zeroBy (k+1)) =
      (W.law (i+2)).real (zeroBy k) + W.r*(W.law i).real (zeroBy k) := by
  have he : zeroBy (k+1) =ᵐ[W.law (i+1)] tail ⁻¹' zeroBy k := by
    filter_upwards [W.start (i+1)] with w hw
    apply propext
    constructor
    · rintro ⟨_|n,h,hx⟩
      · exact False.elim (Nat.succ_ne_zero i (hw.symm.trans hx))
      exact ⟨n,Nat.le_of_succ_le_succ h,hx⟩
    rintro ⟨n,hn,hx⟩
    exact ⟨n+1,Nat.succ_le_succ hn,hx⟩
  rw [measureReal_congr he,r]
  have hu := W.hu
  have hh := W.step i _ (seen k)
  field_simp
  linarith

theorem finite_upper (k i : ℕ) : (W.law i).real (zeroBy k) ≤ W.r^i := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => rw [W.zero (Subset.rfl),pow_zero]
    | succ i =>
      have he : zeroBy 0 =ᵐ[W.law (i+1)] (∅ : Set Path) := by
        filter_upwards [W.start (i+1)] with w hw
        apply propext
        change w ∈ zeroBy 0 ↔ w ∈ (∅ : Set Path)
        simp [zeroBy,hw]
      rw [measureReal_congr he,measureReal_empty]
      exact pow_nonneg W.positive.le _
  | succ k ih =>
    cases i with
    | zero => rw [W.zero (later (Nat.zero_le _)),pow_zero]
    | succ i =>
      apply le_of_mul_le_mul_left _ (show 0 < 1+W.r from add_pos one_pos W.positive)
      rw [W.recurrence]
      refine (add_le_add (ih _) (mul_le_mul_of_nonneg_left (ih _) W.positive.le)).trans_eq ?_
      ring

theorem tendsto (i : ℕ) :
    Tendsto (fun k => (W.law i).real (zeroBy k)) atTop (𝓝 ((W.law i).real ever)) :=
  (ENNReal.tendsto_toReal (measure_ne_top (W.law i) ever)).comp (tendsto_measure_iUnion_atTop later)

theorem exact_hit (n : ℕ) : (W.law n).real ever = W.r^n := by
  apply escape (p:=fun i => (W.law i).real ever) W.positive.le W.strict
    (W.zero (subset_iUnion zeroBy 0))
  · exact fun i => ⟨measureReal_nonneg,le_of_tendsto' (W.tendsto i) fun k => W.finite_upper k i⟩
  intro i
  have hh := ((W.tendsto (i+1)).comp (tendsto_add_atTop_nat 1)).const_mul (1+W.r)
  refine tendsto_nhds_unique (hh.congr ?_) ((W.tendsto (i+2)).add ((W.tendsto i).const_mul W.r))
  exact W.recurrence i

theorem positive_survival {n : ℕ} (hn : 0 < n) :
    (W.law n).real everᶜ = 1-(W.down/W.up)^n ∧ 0 < (W.law n).real everᶜ ∧
    ∀ C : Set ℕ, (∀ i ∈ C, 0 < i) → (∀ i, i+1 ∈ C → i ∈ C) → C = ∅ := by
  rw [measureReal_compl (s:=ever) (MeasurableSet.iUnion seen),W.exact_hit]
  have hh : (W.law n).real univ = 1 := by simp
  rw [hh]
  exact ⟨rfl,sub_pos.mpr (pow_lt_one₀ W.positive.le W.strict hn.ne'),fun _ => noSafe⟩

end Walk
end Escape
end RenewableSelfRevision.JumpAudit
