import RenewableSelfRevision.Allocation.Geometry

/-! Any full-scale demands whose normalizations converge, including but
not restricted to bounded finite-size corrections. -/
noncomputable section
namespace RenewableSelfRevision.Allocation
open Finset Filter Topology
open scoped Classical
variable {J I : Type*} [Fintype I] [Fintype J] (N : J → Finset I)
open Joint Service Probe Upper
variable (d : J → ℝ) (U : Finset J) (y : I → ℝ) {B : ℝ}
variable (D : ℝ → J → ℝ)

def normal (B : ℝ) (j : J) := D B j / B
def assay (B : ℝ) (x : I → ℝ) (_ : Unit) :=
  ∃ z, Served N (fun i => B*(1-x i)) (D B) z

theorem finite_test (hB : 0 < B) (hd : ∀ j, 0 ≤ D B j) (hy : y ∈ box I) :
    assay N D B y () ↔ y ∈ domain N (normal D B) := by
  have hn : ∀ i, 0 ≤ B*(1-y i) := fun i =>
    mul_nonneg hB.le (sub_nonneg.mpr (hy.2 i))
  rw [assay,flow_test N hn hd]
  rw [domain,Set.mem_setOf,and_iff_right hy]
  refine forall_congr' fun u => ?_
  unfold load slack normal
  rw [← sum_div,le_sub_comm,div_le_iff₀ hB,← mul_sum,sum_sub_distrib]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  rw [mul_comm B]

omit [Fintype I] [Fintype J] in
theorem slack_tends (ht : ∀ j, Tendsto (fun b => D b j/b) atTop (𝓝 (d j))) :
    Tendsto (fun b => slack N (normal D b) U) atTop (𝓝 (slack N d U)) :=
  (tendsto_finset_sum U (fun j _ => ht j)).const_sub _

omit [Fintype I] in
theorem uniform_slack (hc : clear N d)
    (ht : ∀ j, Tendsto (fun b => D b j/b) atTop (𝓝 (d j))) {e : ℝ} (he : 0 < e) :
    ∀ᶠ B in atTop, ∀ u, (1-e)*slack N d u ≤ slack N (normal D B) u ∧
      slack N (normal D B) u ≤ (1+e)*slack N d u := by
  rw [eventually_all]
  intro u
  rcases u.eq_empty_or_nonempty with h|h
  · subst u; simp [slack]
  have hs := slack_tends N d u D ht
  have hp := mul_pos he (hc u h)
  exact ((hs.eventually_const_lt (show (1-e)*slack N d u < slack N d u by linarith)).and
    (hs.eventually_lt_const (show slack N d u < (1+e)*slack N d u by linarith))).mono
    fun _ h => ⟨h.1.le,h.2.le⟩

theorem operating_test (hc : clear N d)
    (ht : ∀ j, Tendsto (fun b => D b j/b) atTop (𝓝 (d j)))
    (hn : ∀ᶠ B in atTop, ∀ j, 0 ≤ D B j) :
    brackets (domain N d) (assay N D) := by
  intro e he
  filter_upwards [uniform_slack N d D hc ht he.1,hn,eventually_gt_atTop 0] with B h hd hb
  intro x hx t
  cases t
  rw [finite_test N x D hb hd hx]
  have hu : 0 < 1-e := sub_pos.mpr he.2
  have hv : 0 < 1+e := by linarith [he.1]
  constructor
  · intro hm
    rw [dilate_image hu] at hm
    obtain ⟨v,hv',rfl⟩ := hm
    refine ⟨hx,fun u => ?_⟩
    rw [load_smul]
    exact (mul_le_mul_of_nonneg_left (hv'.2 u) hu.le).trans (h u).1
  · intro hm
    refine ⟨⟨fun i => mul_nonneg (inv_nonneg.mpr hv.le) (hx.1 i),fun i => ?_⟩,fun u => ?_⟩
    · exact (mul_le_of_le_one_right (inv_nonneg.mpr hv.le) (hx.2 i)).trans
        (inv_le_one_of_one_le₀ (by linarith [he.1]))
    · rw [load_smul,inv_mul_le_iff₀ hv]
      exact (hm.2 u).trans (h u).2

end RenewableSelfRevision.Allocation
