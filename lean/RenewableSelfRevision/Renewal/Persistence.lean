import RenewableSelfRevision.Renewal.Series
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.Finset.Max

/-!
For finite substochastic real matrices, a positive limit of the masses
of consecutive completions requires and suffices for accessibility of
a closed stochastic subset. Proof by the maximum of the harmonic limit.
-/
set_option autoImplicit false
noncomputable section
namespace RenewableSelfRevision.Renewal
open Filter Topology
variable {S : Type} [Fintype S] {K : S → S → ℝ} {μ : S → ℝ}

def survival (K : S → S → ℝ) (x : S) : ℝ := ⨅ n, tailWeight K n x

def reached (μ : S → ℝ) (K : S → S → ℝ) (x : S) : Prop :=
  ∃ a, 0 < μ a ∧ Relation.ReflTransGen (fun i j => 0 < K i j) a x

def stochasticSet (K : S → S → ℝ) (A : Set S) : Prop :=
  ∀ x ∈ A, (∑ y, K x y) = 1 ∧ ∀ y, 0 < K x y → y ∈ A

theorem tail_anti (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y ≤ 1) (x : S) :
    Antitone (fun n => tailWeight K n x) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing x with
  | zero =>
    simp only [tailWeight, mul_one]
    exact hs x
  | succ n ih =>
    conv_lhs => rw [tailWeight]
    conv_rhs => rw [tailWeight]
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (hK x y)

theorem tail_limit (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y ≤ 1) (x : S) :
    Tendsto (fun n => tailWeight K n x) atTop (𝓝 (survival K x)) := by
  apply tendsto_atTop_ciInf (tail_anti hK hs x)
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact tail_nonneg hK n x

theorem survival_nonneg (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y ≤ 1) (x : S) :
    0 ≤ survival K x :=
  ge_of_tendsto' (tail_limit hK hs x) fun n => tail_nonneg hK n x

theorem mass_limit (μ : S → ℝ) (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y ≤ 1) :
    Tendsto (mass μ K) atTop (𝓝 (∑ x, μ x * survival K x)) := by
  exact tendsto_finset_sum _ (fun x _ => (tail_limit hK hs x).const_mul (μ x))

theorem survival_harmonic (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y ≤ 1) (x : S) :
    survival K x = ∑ y, K x y * survival K y := by
  have h := (tail_limit hK hs x).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h (mass_limit (K x) hK hs)

theorem stochastic_survival (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y ≤ 1)
    {A : Set S} (ha : stochasticSet K A) (x : S) (hx : x ∈ A) :
    survival K x = 1 := by
  have one : ∀ n y, y ∈ A → tailWeight K n y = 1 := by
    intro n
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro y hy
      rw [tailWeight, ← (ha y hy).1]
      apply Finset.sum_congr rfl
      intro z _
      rcases (hK y z).eq_or_lt with he | hp
      · rw [← he, zero_mul]
      · rw [ih z ((ha y hy).2 z hp), mul_one]
  have hc : Tendsto (fun n => tailWeight K n x) atTop (𝓝 1) := by
    have e : (fun n => tailWeight K n x) = fun _ => (1 : ℝ) :=
      funext (fun n => one n x hx)
    rw [e]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique (tail_limit hK hs x) hc

theorem positive_predecessor (hK : ∀ x y, 0 ≤ K x y) (hs : ∀ x, ∑ y, K x y ≤ 1)
    {x y : S} (h : Relation.ReflTransGen (fun i j => 0 < K i j) x y)
    (hy : 0 < survival K y) : 0 < survival K x := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hy
  | @head a c hac _ ih =>
    rw [survival_harmonic hK hs a]
    exact (weighted_pos (hK a) (survival_nonneg hK hs)).mpr ⟨c, hac, ih⟩

theorem positive_limit_of_reached (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y)
    (hs : ∀ x, ∑ y, K x y ≤ 1)
    (hr : ∃ A : Set S, stochasticSet K A ∧ ∃ x ∈ A, reached μ K x) :
    0 < ∑ x, μ x * survival K x := by
  obtain ⟨A, ha, x, hx, a, hm, hp⟩ := hr
  have h1 := stochastic_survival hK hs ha x hx
  have h2 : 0 < survival K x := by rw [h1]; exact zero_lt_one
  exact (weighted_pos hμ (survival_nonneg hK hs)).mpr
    ⟨a, hm, positive_predecessor hK hs hp h2⟩

theorem reached_of_positive_limit (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y)
    (hs : ∀ x, ∑ y, K x y ≤ 1) (h : 0 < ∑ x, μ x * survival K x) :
    ∃ A : Set S, stochasticSet K A ∧ ∃ x ∈ A, reached μ K x := by
  classical
  obtain ⟨a, ha, ha'⟩ := (weighted_pos hμ (survival_nonneg hK hs)).mp h
  let R := Finset.univ.filter (reached μ K)
  have mem : ∀ x, x ∈ R ↔ reached μ K x := by
    intro x
    exact (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
  have aR : a ∈ R := (mem a).mpr ⟨a, ha, .refl⟩
  obtain ⟨b, hb, hmax⟩ := R.exists_max_image (survival K) ⟨a, aR⟩
  have hb' : 0 < survival K b := lt_of_lt_of_le ha' (hmax _ aR)
  let A := {x | x ∈ R ∧ survival K x = survival K b}
  refine ⟨A, ?_, b, ⟨hb, rfl⟩, (mem b).mp hb⟩
  intro x hx
  obtain ⟨hr, heq⟩ := hx
  have follows : ∀ y, 0 < K x y → y ∈ R := by
    intro y hy
    obtain ⟨s, hm, hw⟩ := (mem x).mp hr
    exact (mem y).mpr ⟨s, hm, hw.tail hy⟩
  have le : ∀ y ∈ Finset.univ, K x y * survival K y ≤ K x y * survival K b := by
    intro y _
    rcases (hK x y).eq_or_lt with e | hp
    · rw [← e, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hmax y (follows y hp)) hp.le
  have hlo : (∑ y, K x y * survival K y) = survival K b :=
    (survival_harmonic hK hs x).symm.trans heq
  have hhi : (∑ y, K x y * survival K b) ≤ survival K b := by
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (hs x) hb'.le).trans (one_mul _).le
  constructor
  · apply (hs x).eq_of_not_lt
    intro hlt
    have impossible := Finset.sum_le_sum le
    rw [hlo, ← Finset.sum_mul] at impossible
    exact (not_lt_of_ge impossible) ((mul_lt_mul_of_pos_right hlt hb').trans_eq (one_mul _))
  · intro y hy
    have hyr := follows y hy
    refine ⟨hyr, (hmax y hyr).eq_of_not_lt ?_⟩
    intro hlt
    have strict := Finset.sum_lt_sum le
      ⟨y, Finset.mem_univ y, mul_lt_mul_of_pos_left hlt hy⟩
    exact (not_lt_of_ge (hhi.trans hlo.ge)) strict

theorem positive_limit_iff (hμ : ∀ x, 0 ≤ μ x) (hK : ∀ x y, 0 ≤ K x y)
    (hs : ∀ x, ∑ y, K x y ≤ 1) :
    (∃ p : ℝ, 0 < p ∧ Tendsto (mass μ K) atTop (𝓝 p)) ↔
      ∃ A : Set S, stochasticSet K A ∧ ∃ x ∈ A, reached μ K x := by
  constructor
  · rintro ⟨p, hp, hl⟩
    rw [tendsto_nhds_unique hl (mass_limit μ hK hs)] at hp
    exact reached_of_positive_limit hμ hK hs hp
  · intro h
    exact ⟨_, positive_limit_of_reached hμ hK hs h, mass_limit μ hK hs⟩

end RenewableSelfRevision.Renewal
