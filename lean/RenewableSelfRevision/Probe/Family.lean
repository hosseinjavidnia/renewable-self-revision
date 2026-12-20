import RenewableSelfRevision.Probe.Sandwich
import RenewableSelfRevision.Routed.Readiness
noncomputable section
namespace RenewableSelfRevision.Probe
open Filter Topology MeasureTheory Wiener Coefficient Service Set Upper Markov.Law
open scoped Classical
variable {ι J : Type*} {S : J → Type*} {D : J → Set (ι → ℝ)}
  {g : J → ℝ} {test : ∀ j, ℝ → (ι → ℝ) → S j → Prop}

def family (D : J → Set (ι → ℝ)) := box ι ∩ ⋂ j, D j

def allChecks (test : ∀ j, ℝ → (ι → ℝ) → S j → Prop)
    (B : ℝ) (x : ι → ℝ) (i : ∀ j, S j) := ∀ j, test j B x (i j)

theorem family_geometry [Finite J] (h : ∀ j, Joint.Geometry (D j) (g j)) :
    ∃ γ, Joint.Geometry (family D) γ := by
  have he : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ j, c < g j := by
    rw [eventually_all]
    exact fun j => (gt_mem_nhds (h j).pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨γ,hg,hg'⟩ := (he.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  refine ⟨γ,box_geometry.convex.inter (convex_iInter fun j => (h j).convex),?_,?_,
    fun _ hx => hx.1.2,fun _ hx => hx.1.1,hg'.1,
    box_geometry.compact.inter_right (isClosed_iInter fun j => (h j).compact.isClosed)⟩
  · intro x hx y hy le
    exact ⟨box_down _ hx.1 _ hy le,
      mem_iInter.mpr fun j => (h j).down _ (mem_iInter.mp hx.2 j) _ hy le⟩
  · exact ⟨⟨fun _ => hg'.1.le,fun _ => hg'.2.le⟩,
      mem_iInter.mpr fun j => (h j).down _ (h j).box _
        (fun _ => hg'.1.le) (fun _ => (hg j).le)⟩

theorem shrink_box {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) {x : ι → ℝ} (hx : x ∈ box ι) :
    b • x ∈ box ι :=
  ⟨fun j => mul_nonneg hb.1 (hx.1 j),fun j =>
    mul_le_one₀ (hb.2) (hx.1 j) (hx.2 j)⟩

theorem family_bracket [Finite J] (h : ∀ j, brackets (D j) (test j)) :
    brackets (family D) (allChecks test) := by
  intro e he
  have m := eventually_all.mpr fun j => h j e he
  filter_upwards [m] with B hB x hx i
  constructor
  · intro hi j
    exact (hB j x hx (i j)).1 (mem_iInter.mp hi.2 j)
  · intro ht
    have hb : (1+e)⁻¹ ∈ Icc (0:ℝ) 1 := ⟨inv_nonneg.mpr (by linarith [he.1]),
      (inv_lt_one_of_one_lt₀ (by linarith [he.1])).le⟩
    exact ⟨shrink_box hb hx,mem_iInter.mpr fun j => (hB j x hx (i j)).2 (ht j)⟩

variable {T : Type*} {G : Set (ι → ℝ)} {φ : ℝ → (ι → ℝ) → T → Prop} {γ : ℝ}

theorem smaller {x : ι → ℝ} {e : ℝ} (he : e ∈ Ioo (0:ℝ) 1) (hg : Joint.Geometry G γ)
    (hx : x ∈ dilate (1-e) G) : x ∈ box ι := by
  rw [dilate_image (sub_pos.mpr he.2)] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  exact shrink_box ⟨(sub_pos.mpr he.2).le,(sub_lt_self _ he.1).le⟩ ⟨hg.nn _ hy,hg.cap _ hy⟩

theorem intoRegion {b : ℝ} (hb : 0 < b) (x : ι → ℝ) :
    inRegion G b x ↔ x ∈ dilate b G := by
  rw [dilate_image hb]
  constructor
  · rintro ⟨g,hg,hx⟩
    exact ⟨g,hg,funext fun j => (hx j).symm⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨g,hg,fun j => rfl⟩

theorem approximate (hg : Joint.Geometry G γ) (h : brackets G φ) :
    ∃ d : ℝ → ℝ, Tendsto d atTop (𝓝 0) ∧
    ∀ᶠ B in atTop, d B ∈ Ioo (0:ℝ) 1 ∧ ∀ i,
      Routed.dilation G (1-d B) ⊆ {x | x ∈ box ι ∧ φ B x i} ∧
      {x | x ∈ box ι ∧ φ B x i} ⊆ Routed.dilation G (1+d B) := by
  obtain ⟨d,hd,hd'⟩ := vanishing h
  refine ⟨d,hd,?_⟩
  filter_upwards [hd'] with B hB
  refine ⟨hB.1,fun i => ⟨?_,?_⟩⟩
  · intro x hx
    have ha := (intoRegion (G:=G) (sub_pos.mpr hB.1.2) x).mp hx
    have hb := smaller hB.1 hg ha
    exact ⟨hb,(hB.2 x hb i).1 ha⟩
  · intro x hx
    exact (intoRegion (G:=G) (add_pos zero_lt_one hB.1.1) x).mpr ((hB.2 x hx.1 i).2 hx.2)
end RenewableSelfRevision.Probe
