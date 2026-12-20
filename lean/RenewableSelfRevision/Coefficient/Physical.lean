import RenewableSelfRevision.Coefficient.WienerStart
import RenewableSelfRevision.Wiener.Reflection

/-!
# Reflection with arbitrary initial forced deficits on the half line

Each physical coordinate reflects. A splice carries all endpoints forward
exactly. Resetting the free coordinates lowers their paths throughout the suffix.
-/

namespace RenewableSelfRevision.Coefficient
open Filter Set MeasureTheory RenewableSelfRevision.Wiener RenewableSelfRevision.LogConcave
open scoped NNReal Topology

variable {E I F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : I ⊕ F → E →L[ℝ] ℝ)
    {G : Set (I ⊕ F → ℝ)} {S T : ℝ} {x : I → ℝ}

def useHistory (w : C(ℝ≥0,E)) (T : ℝ) (i : I ⊕ F) : Set ℝ :=
  (fun t => uses R w t i) '' Icc 0 T

theorem useHistory_bdd (w : C(ℝ≥0,E)) (T : ℝ) (i : I ⊕ F) :
    BddBelow (useHistory R w T i) :=
  (isCompact_Icc.image ((continuous_apply _).comp (uses_continuous R w))).bddBelow

noncomputable def physical (x : I → ℝ) (w : C(ℝ≥0,E)) (T : ℝ) (i : I ⊕ F) : ℝ :=
  reflected (Sum.elim x (fun _ => 0) i) (uses R w T i) (useHistory R w T i)

def ready (G : Set (I ⊕ F → ℝ)) (T : ℝ) (x : I → ℝ) : Set C(ℝ≥0,E) :=
  {w | ∀ t ∈ Icc 0 T, physical R x w t ∈ G}

noncomputable def endpoint (x : I → ℝ) (w : C(ℝ≥0,E)) (T : ℝ) (i : I) : ℝ :=
  physical R x w T (.inl i)

noncomputable def displacement (w : C(ℝ≥0,E)) (T : ℝ) (i : I) : ℝ :=
  uses R w T (.inl i)

theorem physical_nonneg (x : I → ℝ) (w : C(ℝ≥0,E)) (hT : 0 ≤ T) :
    0 ≤ physical R x w T :=
  fun i => reflected_nonneg (useHistory_bdd R w T i) ⟨T, right_mem_Icc.mpr hT, rfl⟩ _

theorem endpoint_mem (hd : Downward G) (hT : 0 ≤ T) {w : C(ℝ≥0,E)}
    (hw : w ∈ ready R G T x) : endpoint R x w T ∈ startDomain G := by
  have hh := hw T (right_mem_Icc.mpr hT)
  have hn := physical_nonneg R x w hT
  refine hd _ hh _ ?_ ?_
  · rintro (i|j)
    · exact hn (.inl i)
    · exact le_rfl
  · rintro (i|j)
    · exact le_rfl
    · exact hn (.inr j)

theorem useHistory_splice (w v : C(ℝ≥0,E)) (hS : 0 ≤ S) (hT : 0 ≤ T) (i : I ⊕ F) :
    useHistory R (splice S.toNNReal (w,v)) (S+T) i =
      useHistory R w S i ∪ ((fun a => uses R w S i + a) '' useHistory R v T i) := by
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    rcases le_total t S with h|h
    · exact Or.inl ⟨t,⟨ht.1,h⟩,by simp [uses, splice_first w v h]⟩
    · refine Or.inr ⟨_,⟨t-S,⟨sub_nonneg.mpr h,by linarith [ht.2]⟩,rfl⟩,?_⟩
      have hh := splice_last w v hS (sub_nonneg.mpr h)
      rw [add_sub_cancel] at hh
      simp only [uses, hh, map_add]
  · rintro _ (⟨t,ht,rfl⟩|⟨_,⟨t,ht,rfl⟩,rfl⟩)
    · exact ⟨t,⟨ht.1,by linarith [ht.2]⟩,by simp [uses, splice_first w v ht.2]⟩
    · exact ⟨S+t,⟨add_nonneg hS ht.1,add_le_add_left ht.2 _⟩,
        by simp [uses, splice_last w v hS ht.1]⟩

theorem physical_splice (x : I → ℝ) (w v : C(ℝ≥0,E)) (hS : 0 ≤ S)
    (hT : 0 ≤ T) (i : I ⊕ F) :
    physical R x (splice S.toNNReal (w,v)) (S+T) i =
      reflected (physical R x w S i) (uses R v T i) (useHistory R v T i) := by
  unfold physical
  rw [useHistory_splice R w v hS hT,
    show uses R (splice S.toNNReal (w,v)) (S+T) i =
      uses R w S i + uses R v T i by simp [uses, splice_last w v hS hT]]
  exact reflected_join (useHistory_bdd R w S i) (useHistory_bdd R v T i) _ _ _

theorem endpoint_splice (x : I → ℝ) (w v : C(ℝ≥0,E)) (hS : 0 ≤ S) (hT : 0 ≤ T) :
    endpoint R x (splice S.toNNReal (w,v)) (S+T) =
      endpoint R (endpoint R x w S) v T :=
  funext fun _ => physical_splice R x w v hS hT _

theorem ready_splice (hd : Downward G) (hS : 0 ≤ S) (hT : 0 ≤ T) (x : I → ℝ)
    (w v : C(ℝ≥0,E)) (h : splice S.toNNReal (w,v) ∈ ready R G (S+T) x) :
    w ∈ ready R G S x ∧ v ∈ ready R G T (endpoint R x w S) := by
  constructor
  · intro t ht
    have hh := h t ⟨ht.1,ht.2.trans (le_add_of_nonneg_right hT)⟩
    convert hh using 1
    ext i
    unfold physical useHistory
    have he (r : ℝ) (hr : r ∈ Icc 0 t) : uses R w r i =
        uses R (splice S.toNNReal (w,v)) r i := by
      simp [uses, splice_first w v (hr.2.trans ht.2)]
    rw [he t (right_mem_Icc.mpr ht.1), image_congr he]
  · intro t ht
    refine hd _ (h (S+t) ⟨add_nonneg hS ht.1,add_le_add_left ht.2 _⟩) _
      (physical_nonneg R _ _ ht.1) ?_
    intro i
    rw [physical_splice R x w v hS ht.1]
    cases i with
    | inl i => exact le_rfl
    | inr j => exact reflected_mono (useHistory_bdd R _ _ _) (physical_nonneg R x w hS _) _


theorem physical_start_continuous (w : C(ℝ≥0,E)) (hT : 0 ≤ T) :
    Continuous (fun x => physical R x w T) := by
  refine continuous_pi ?_
  rintro (i|j)
  · let f (z : ℝ) := reflected z (uses R w T (.inl i)) (useHistory R w T (.inl i))
    have hh : LipschitzWith 1 f := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      let g (s : Time T) := uses R w s.val (.inl i)
      have he : range g = useHistory R w T (.inl i) := by
        ext u
        exact ⟨fun ⟨s,h⟩ => ⟨s.val,s.property,h⟩, fun ⟨s,hs,h⟩ => ⟨⟨s,hs⟩,h⟩⟩
      have hb : BddBelow (range g) := he.symm ▸ useHistory_bdd R w T (.inl i)
      have h := reflected_lipschitz g g hb hb (show |x-y| ≤ |x-y| from le_rfl)
        (δ := 0) (by simp) ⟨T, right_mem_Icc.mpr hT⟩
      rw [he] at h
      simpa only [Real.dist_eq, NNReal.coe_one, one_mul, mul_zero, add_zero] using h
    exact hh.continuous.comp (continuous_apply i)
  · simp only [physical, Sum.elim_inr]
    exact continuous_const

theorem ready_start_closed (hc : IsClosed G) (T : ℝ) (w : C(ℝ≥0,E)) :
    IsClosed {x | w ∈ ready R G T x} := by
  change IsClosed {x | ∀ t ∈ Icc 0 T, physical R x w t ∈ G}
  simp only [setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun ht =>
    hc.preimage (physical_start_continuous R w ht.1)

variable [Fintype I] [Fintype F]

noncomputable def useWindow (T : ℝ) (w : C(ℝ≥0,E)) :
    C(Time T,I ⊕ F → ℝ) :=
  ⟨fun s => uses R w s.val, (uses_continuous R _).comp continuous_subtype_val⟩

omit [Fintype I] [Fintype F] in
theorem useWindow_continuous (T : ℝ) : Continuous (useWindow R T) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  change Continuous (fun p : C(ℝ≥0,E) × Time T => R i (p.1 p.2.val.toNNReal - p.1 0))
  fun_prop

theorem physical_path_continuous (x : I → ℝ) (hT : 0 ≤ T) :
    Continuous (fun w => physical R x w T) := by
  let t : Time T := ⟨T, right_mem_Icc.mpr hT⟩
  have hh := (reflection_continuous (Sum.elim x (fun _ : F => 0)) t).comp
    (useWindow_continuous R T)
  convert hh using 1
  ext w i
  change reflected _ _ _ = reflected _ _ _
  congr 1
  ext u
  exact ⟨fun ⟨s,hs,h⟩ => ⟨⟨⟨s,hs⟩,hs.2⟩,h⟩, fun ⟨s,h⟩ => ⟨s.val.val,s.val.property,h⟩⟩

theorem ready_closed (hc : IsClosed G) (T : ℝ) (x : I → ℝ) :
    IsClosed (ready R G T x) := by
  simp only [ready, setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun ht =>
    hc.preimage (physical_path_continuous R x ht.1)


end RenewableSelfRevision.Coefficient

