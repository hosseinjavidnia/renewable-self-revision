import RenewableSelfRevision.Lower.Words

/-! The covariance support is the image of the driving linear map. Zero
probability actions require no support condition. -/
noncomputable section
namespace RenewableSelfRevision.Lower
open Markov Markov.Law Finset
open scoped Classical InnerProductSpace
variable {S A κ X E U : Type*} [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (Q : Law S A) (o : S) (M : S → A → E)
  {T : ℝ} (ht : 0 < T) {i : S} {C : ℝ} {w : List A}

abbrev support := LinearMap.range (Q.driver o M).toLinearMap

theorem step_support (i : S) (a : A) (h : 0 < Q.p i a) :
    M i a ∈ support Q o M := by
  let k := Real.sqrt (Q.weight o i * Q.p i a)
  have he : k • M i a ∈ support Q o M :=
    LinearMap.mem_range.mpr ⟨Pi.single (i,a) 1,Q.driver_single o M _⟩
  have hk : 0 < k := Real.sqrt_pos.mpr (mul_pos (Q.weight_pos o _) h)
  simpa only [inv_smul_smul₀ hk.ne'] using (support Q o M).smul_mem k⁻¹ he

theorem driver_path (h : Q.admissible i w) :
    Q.accumulated M i w ∈ support Q o M := by
  induction w generalizing i with
  | nil => exact Submodule.zero_mem _
  | cons a w ih => exact Submodule.add_mem _ (step_support Q o M i a h.1) (ih h.2)

theorem interpolated_support (h : Q.admissible i w) (t : ℝ) :
    Q.line M i w t ∈ support Q o M := by
  induction w generalizing i t with
  | nil => exact Submodule.zero_mem _
  | cons a w ih =>
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (step_support Q o M i a h.1)) (ih h.2 _)

theorem path_support (h : Q.admissible i w) (C : ℝ) (t : Time T) :
    Q.scaledPath M i T C w t ∈ support Q o M :=
  Submodule.smul_mem _ _ (interpolated_support Q o M h _)

variable [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : κ → S → A → List ℝ)
    (G : Set (X × C(Time T,E))) (update : X → C(Time T,E) → X)
    (pos : X → U) (H : E →L[ℝ] U)

def moves : Prop :=
  ∀ x w, (x,w) ∈ G → w ⟨0,le_rfl,ht.le⟩ = 0 →
    (∀ t, w t ∈ support Q o M) →
      pos (update x w) = pos x + H (w (Wiener.lastTime ht.le))

theorem route_displacement (hm : moves Q o M ht G update pos H)
    {k : ℕ} {s : S × X} (hr : Route Q M L G update C k s w) :
    ∃ y, pos y = pos s.2 + C⁻¹ • H (Q.accumulated M s.1 w) := by
  induction hr with
  | done s => exact ⟨s.2,by simp [accumulated]⟩
  | @join k s v w hv ha _ ih =>
    obtain ⟨y,hy⟩ := ih
    have hh := hm s.2 _ ha.2 (Q.scaledPath_zero M s.1 ht.le C v.val)
      (path_support Q o M hv C)
    rw [block,Wiener.lastTime,Q.full_endpoint M s.1 ht.le C
      ((mem_histories ..).mp v.property),map_smul] at hh
    refine ⟨y,?_⟩
    rw [hy,accumulated_append,map_add,smul_add,← add_assoc]
    simp only [next,block,hh]

end RenewableSelfRevision.Lower
