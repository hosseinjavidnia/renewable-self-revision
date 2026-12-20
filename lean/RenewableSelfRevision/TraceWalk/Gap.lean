import RenewableSelfRevision.TraceWalk.Events
import RenewableSelfRevision.Joint.Pressure

/-! A steeper path can remain under the wall only if the shallower path
has a positive uniform margin. This is pathwise, including corners. -/
noncomputable section
namespace RenewableSelfRevision.TraceWalk
open scoped Classical
variable {ι : Type*} [Fintype ι] (v m : ι → ℝ) (G : Set (ι → ℝ)) (B : ℝ)
open Wiener Coefficient

variable {G} {x : ι → ℝ} {γ T : ℝ} (hg : Joint.Geometry G γ)

def Room (G : Set (ι → ℝ)) (x : ι → ℝ) :=
  ∃ d : ℝ, 0 < d ∧ (fun i => x i + d) ∈ G

include hg in
omit [Fintype ι] in
theorem room_zero : Room G 0 :=
  ⟨γ,hg.pos,by simpa using hg.box⟩

omit [Fintype ι] in
theorem room_of_interior (hx : x ∈ interior G) [Finite ι] : Room G x := by
  have hh : Continuous (fun d : ℝ => fun i => x i + d) :=
    continuous_pi fun _ => continuous_const.add continuous_id
  have hr : ∀ᶠ d : ℝ in nhdsWithin 0 (Set.Ioi 0), (fun i => x i+d) ∈ G :=
    (hh.continuousWithinAt (x:=0)).eventually (show ∀ᶠ y in nhds ((fun i => x i+0) : ι → ℝ),
      y ∈ G from by simpa [Filter.eventually_mem_set] using mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨d,h,h'⟩ := (hr.and self_mem_nhdsWithin).exists
  exact ⟨d,h',h⟩

omit [Fintype ι] in
theorem shallow_nn {y z : C(Time T,ι → ℝ)} {a : ℝ} (ha : 0 < a)
    (he : ∀ t i, z t i = y t i + a*(t:ℝ)) (t : Time T) (i : ι) :
    reflectionAt x y t i ≤ reflectionAt x z t i := by
  obtain ⟨h,h'⟩ := reflected_bounds (prefix_bounded z t i) (x i) (z t i)
  apply (reflected_le_iff (prefix_bounded y t i)).mpr
  constructor
  · change _ ≤ reflectionAt x z t i at h
    rw [he] at h
    linarith only [h,mul_nonneg ha.le t.property.1]
  · rintro _ ⟨s,rfl⟩
    have hu := h' _ (Set.mem_range_self s)
    change z t i - z s.val i ≤ reflectionAt x z t i at hu
    rw [he,he] at hu
    linarith only [hu,mul_le_mul_of_nonneg_left (show (s.val:ℝ) ≤ t from s.property) ha.le]

theorem near {y : C(Time T,ι → ℝ)} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t s : Time T, s ≤ t → (t:ℝ)-s < δ → ∀ i, y t i - y s i ≤ ε := by
  obtain ⟨δ,hd,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous y.continuous) ε hε
  refine ⟨δ,hd,fun t s hs ht i => ?_⟩
  have hh : dist t s < δ := by
    rwa [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s:ℝ) ≤ t from hs))]
  have hh' := (dist_le_pi_dist _ _ i).trans (h hh).le
  rw [Real.dist_eq,abs_le] at hh'
  exact hh'.2

omit [Fintype ι] in
theorem shallow_late {y z : C(Time T,ι → ℝ)} {a δ : ℝ} (ha : 0 < a)
    (he : ∀ t i, z t i = y t i + a*(t:ℝ))
    (hδ : ∀ t s : Time T, s ≤ t → (t:ℝ)-s < δ → ∀ i, y t i - y s i ≤ γ/2)
    (t : Time T) (ht : δ ≤ t.val) (i : ι) :
    reflectionAt x y t i ≤ max (γ/2) (reflectionAt x z t i - a*δ) := by
  obtain ⟨h,h'⟩ := reflected_bounds (prefix_bounded z t i) (x i) (z t i)
  apply (reflected_le_iff (prefix_bounded y t i)).mpr
  constructor
  · apply le_max_of_le_right
    change _ ≤ reflectionAt x z t i at h
    rw [he] at h
    linarith only [h,mul_le_mul_of_nonneg_left ht ha.le]
  · rintro _ ⟨s,rfl⟩
    rcases lt_or_ge (t.val - s.val.val) δ with hl|hl
    · exact le_max_of_le_left (hδ t s.val s.property hl i)
    apply le_max_of_le_right
    have hu := h' _ (Set.mem_range_self s)
    change z t i - z s.val i ≤ reflectionAt x z t i at hu
    rw [he,he] at hu
    linarith only [hu,mul_le_mul_of_nonneg_left hl ha.le]

omit [Fintype ι] in
theorem shallow_early {y : C(Time T,ι → ℝ)} {δ : ℝ} (hT : 0 ≤ T)
    (h0 : y ⟨0,le_refl _,hT⟩ = 0) (hx : 0 ≤ x)
    (hδ : ∀ t s : Time T, s ≤ t → (t:ℝ)-s < δ → ∀ i, y t i - y s i ≤ γ/2)
    (t : Time T) (ht : t.val < δ) (i : ι) :
    reflectionAt x y t i ≤ x i + γ/2 := by
  apply (reflected_le_iff (prefix_bounded y t i)).mpr
  constructor
  · apply add_le_add_left
    have hh := hδ t ⟨0,le_refl _,hT⟩ t.property.1 (by simpa using ht) i
    simpa [h0] using hh
  · rintro _ ⟨s,rfl⟩
    have hh := hδ t s.val s.property (lt_of_le_of_lt (sub_le_self _ s.val.property.1) ht) i
    exact hh.trans (le_add_of_nonneg_left (hx i))

theorem blend {u v a δ γ β : ℝ} (hg : 0 ≤ γ) (hu : u ≤ v)
    (hv : v ≤ 1) (hs : u ≤ max (γ/2) (v-a*δ))
    (hb : 0 ≤ β) (hh : β ≤ 1) (hb' : β ≤ a*δ) :
    u+β*(γ/2) ≤ (1-β)*v + β*γ := by
  rcases le_max_iff.mp hs with h|h
  · linarith only [hu,mul_le_mul_of_nonneg_left h hb,
      mul_le_mul_of_nonneg_left hu hb,mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hh)]
  · linarith only [h,hb',mul_le_mul_of_nonneg_left hv hb,mul_nonneg hb hg]

include hg in
theorem gap {y z : C(Time T,ι → ℝ)} {a : ℝ} (ha : 0 < a)
    (he : ∀ t i, z t i = y t i + a*(t:ℝ))
    (hT : 0 ≤ T) (h0 : y ⟨0,le_refl _,hT⟩ = 0)
    (hx : 0 ≤ x) (hi : Room G x)
    (hz : z ∈ reflectedEvent T G x) : (0,y) ∈ inside G x T := by
  obtain ⟨q,hq,hxq⟩ := hi
  obtain ⟨δ,hd,hδ⟩ := near (y:=y) (half_pos (lt_min hg.pos hq))
  let β := min 1 (a*δ)
  have hb : 0 < β := lt_min one_pos (mul_pos ha hd)
  let r := min (q/2) (β*(γ/2))
  have hr : 0 < r := lt_min (half_pos hq) (mul_pos hb (half_pos hg.pos))
  refine ⟨r,hr,hr,fun t => ?_⟩
  have hn : 0 ≤ (fun i => reflectionAt x y t i + r) :=
    fun i => add_nonneg (reflection_nn x T _ _ i) hr.le
  rcases lt_or_ge t.val δ with ht|ht
  · apply hg.down _ hxq _ hn
    intro i
    have hh := shallow_early hT h0 hx hδ t ht i
    linarith only [hh,min_le_right γ q,show r ≤ q/2 from min_le_left _ _]
  · have hc := hg.convex (hz t) hg.box (sub_nonneg.mpr (show β ≤ 1 from min_le_left _ _))
      hb.le (by ring)
    apply hg.down _ hc _ hn
    intro i
    have hs := shallow_late (x:=x) ha he hδ t ht i
    have hs' := hs.trans (max_le_max (div_le_div_of_nonneg_right
      (min_le_left γ q) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
    exact le_trans (add_le_add_left (min_le_right _ _) _) (blend hg.pos.le
      (shallow_nn ha he t i) (hg.cap _ (hz t) i) hs' hb.le (min_le_left _ _) (min_le_right _ _))



end RenewableSelfRevision.TraceWalk
