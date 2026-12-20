import RenewableSelfRevision.Allocation.Divisible
import RenewableSelfRevision.Probe.Apply

/-! The guard is determined by the actual set of compatible inputs
and the stages that require them. -/
noncomputable section
namespace RenewableSelfRevision.Allocation
open Finset Filter Topology
open scoped Classical
variable {J I : Type*} [Fintype I] [Fintype J] (N : J → Finset I)
open Joint Service Probe Upper
variable (d : J → ℝ) (U : Finset J) (y : I → ℝ) {B : ℝ}

def slack := ((U.biUnion N).card : ℝ) - ∑ j ∈ U, d j
def load := ∑ i ∈ U.biUnion N, y i
def domain := {v | v ∈ box I ∧ ∀ u : Finset J, load N u v ≤ slack N d u}
def clear := ∀ u : Finset J, u.Nonempty → 0 < slack N d u

omit [Fintype I] [Fintype J] in
theorem load_smul (t : ℝ) : load N U (t • y) = t*load N U y := by
  simp [load,mul_sum]

omit [Fintype I] [Fintype J] in
theorem mono : Coefficient.Downward (domain N d) := by
  intro v hv u hu h
  exact ⟨box_down _ hv.1 u hu h,fun a => (sum_le_sum
    (f:=u) (g:=v) (fun i _ => h i)).trans (hv.2 a)⟩

omit [Fintype I] [Fintype J] in
theorem convex : Convex ℝ (domain N d) := by
  intro x hx z hz a b ha hb he
  refine ⟨box_geometry.convex hx.1 hz.1 ha hb he,fun u => ?_⟩
  have ht : load N u (a • x + b • z) = a*load N u x + b*load N u z := by
    simp [load,sum_add_distrib,mul_sum]
  rw [ht]
  exact (add_le_add (mul_le_mul_of_nonneg_left (hx.2 u) ha)
    (mul_le_mul_of_nonneg_left (hz.2 u) hb)).trans_eq (by rw [← add_mul,he,one_mul])

omit [Fintype I] [Fintype J] in
theorem compact : IsCompact (domain N d) := by
  have he : domain N d = box I ∩ ⋂ u : Finset J, {v | load N u v ≤ slack N d u} := by
    ext v; simp [domain]
  rw [he]
  refine box_geometry.compact.inter_right (isClosed_iInter fun u => isClosed_le ?_ continuous_const)
  unfold load
  fun_prop

omit [Fintype I] in
theorem margin (h : clear N d) :
    ∃ γ ∈ Set.Ioo (0:ℝ) 1, (fun _ => γ) ∈ domain N d := by
  have hh : ∀ᶠ t : ℝ in 𝓝 0, ∀ u : Finset J, load N u (fun _ => t) ≤ slack N d u := by
    rw [eventually_all]
    intro u
    rcases u.eq_empty_or_nonempty with h0|hne
    · subst u; simp [load,slack]
    have hc : Continuous (fun t : ℝ => load N u (fun _ => t)) := by unfold load; fun_prop
    exact ((hc.tendsto 0).eventually_lt_const
      (show load N u (fun _ => 0) < slack N d u by simpa [load] using h u hne)).mono
        (fun _ ht => ht.le)
  obtain ⟨γ,hg,hg'⟩ := ((hh.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi _))).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  exact ⟨γ,hg',⟨fun _ => hg'.1.le,fun _ => hg'.2.le⟩,hg⟩

omit [Fintype I] in
theorem geometry (h : clear N d) : ∃ γ, Geometry (domain N d) γ := by
  obtain ⟨γ,hγ,hh⟩ := margin N d h
  exact ⟨γ,convex N d,mono N d,hh,fun _ hv => hv.1.2,fun _ hv => hv.1.1,hγ.1,compact N d⟩

end RenewableSelfRevision.Allocation
