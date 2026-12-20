import RenewableSelfRevision.Nonlinear.Comparison

/-! Exact decomposition on two independent half-line paths. Every
identity centers the driver at its own origin, so the deterministic
splicing identities hold for arbitrary continuous input paths. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Set Real MeasureTheory Filter Topology
open scoped NNReal Classical
variable {κ ι : Type*} [Fintype κ] [Fintype ι]
  {K : ℝ≥0} {b : (κ → ℝ) → (κ → ℝ)} {G : Set (κ → ℝ)}
  (D : (ι → ℝ) →L[ℝ] (κ → ℝ)) {T S : ℝ}
  (x : κ → ℝ) (w v : FullPath κ)

theorem flow_center (hb : LipschitzWith K b) {u z : Path κ T} (h : center u = center z) :
    flow b x u = flow b x z := by
  apply flow_unique _ _ _ hb
  rw [Solves,picard,← h]
  exact solve x u hb

theorem window_val (t : Time T) :
    restrictPath T w t = w t.val.toNNReal := by
  change w (timePoint t) = _
  exact congrArg w (NNReal.eq (Real.coe_toNNReal _ t.property.1).symm)

theorem window_diff (t : Time T) :
    center (restrictPath T w) t = w t.val.toNNReal - w 0 := by
  rw [center_apply,window_val,extend_mem _ _ ⟨le_rfl,t.property.1.trans t.property.2⟩,
    window_val,Real.toNNReal_zero]

theorem flow_segment (hb : LipschitzWith K b) (hx : 0 ≤ x)
    (hs : 0 ≤ S) (ht : 0 ≤ T) (s : Time S) :
    flow b x (restrictPath (S+T) (splice S.toNNReal (w,v)))
      ⟨s.val,s.property.1,s.property.2.trans (le_add_of_nonneg_right ht)⟩ =
      flow b x (restrictPath S w) s := by
  let a : Time (S+T) := ⟨0,le_rfl,add_nonneg hs ht⟩
  have ha : a.val+S ≤ S+T := by simpa [a] using ht
  let p := restrictPath (S+T) (splice S.toNNReal (w,v))
  have he : center (piece a ha p) = center (restrictPath S w) := by
    apply ContinuousMap.ext
    intro r
    rw [piece_diff,window_diff]
    simp only [p,window_val,index,a,zero_add,Real.toNNReal_zero]
    exact Coefficient.splice_first w v r.property.2
  have hu := flow_piece a ha x p hb
  rw [show flow b x p a = x from flow_start x p hb (add_nonneg hs ht) hx,
    flow_center x hb he] at hu
  rw [← hu,piece_apply]
  exact congrArg (flow b x p) (Subtype.ext (zero_add _).symm)

theorem flow_after (hb : LipschitzWith K b) (hx : 0 ≤ x)
    (hs : 0 ≤ S) (ht : 0 ≤ T) (t : Time T) :
    flow b x (restrictPath (S+T) (splice S.toNNReal (w,v)))
      ⟨S+t.val,add_nonneg hs t.property.1,add_le_add_left t.property.2 S⟩ =
      flow b (flow b x (restrictPath S w) (lastTime hs)) (restrictPath T v) t := by
  let a : Time (S+T) := ⟨S,hs,le_add_of_nonneg_right ht⟩
  have ha : a.val+T ≤ S+T := le_rfl
  let p := restrictPath (S+T) (splice S.toNNReal (w,v))
  have he : center (piece a ha p) = center (restrictPath T v) := by
    apply ContinuousMap.ext
    intro r
    rw [piece_diff,window_diff]
    simp only [p,window_val,index,a]
    have h1 := Coefficient.splice_first w v (le_refl S)
    have h2 := Coefficient.splice_last w v hs r.property.1
    rw [← h1] at h2
    exact sub_eq_iff_eq_add'.mpr (by
      have hh := sub_eq_iff_eq_add.mp h2
      rw [hh]
      abel)
  have hu := flow_piece a ha x p hb
  rw [show flow b x p a = _ from flow_segment x w v hb hx hs ht (lastTime hs),
    flow_center _ hb he] at hu
  exact congrArg (fun z : Path κ T => z t) hu

theorem splice_event (hb : LipschitzWith K b) (hx : 0 ≤ x)
    (hs : 0 ≤ S) (ht : 0 ≤ T) :
    splice S.toNNReal (w,v) ∈ event b G (S+T) x ↔
      w ∈ event b G S x ∧ v ∈ event b G T (flow b x (restrictPath S w) (lastTime hs)) := by
  constructor
  · intro h
    exact ⟨fun s => by rw [← flow_segment x w v hb hx hs ht s]; exact h _,
      fun t => by rw [← flow_after x w v hb hx hs ht t]; exact h _⟩
  · rintro ⟨hw,hv⟩ t
    rcases le_total t.val S with h|h
    · have h' := hw (⟨t.val,t.property.1,h⟩ : Time S)
      rw [← flow_segment x w v hb hx hs ht] at h'
      exact h'
    · let r : Time T := ⟨t.val-S,sub_nonneg.mpr h,
        sub_le_iff_le_add'.mpr t.property.2⟩
      have h' := hv r
      rw [← flow_after x w v hb hx hs ht] at h'
      have e : (⟨S+r.val,add_nonneg hs r.property.1,
        add_le_add_left r.property.2 S⟩ : Time (S+T)) = t := Subtype.ext (add_sub_cancel ..)
      rwa [e] at h'

theorem prob_submul (hb : LipschitzWith K b) (ho : Ordered b) (hd : Coefficient.Downward G)
    (hG : IsClosed G) (hs : 0 ≤ S) (ht : 0 ≤ T) :
    prob D b G (S+T) ≤ prob D b G S * prob D b G T := by
  rw [prob_event D hb hG,prob_event D hb hG,prob_event D hb hG,
    ← measureReal_prod_prod]
  have hp := splice_law D S.toNNReal
  rw [← hp.measureReal_preimage (event_measurable 0 hb hG _).nullMeasurableSet]
  refine measureReal_mono ?_
  rintro ⟨u,v⟩ h
  obtain ⟨hu,hv⟩ := (splice_event 0 u v hb le_rfl hs ht).mp h
  exact ⟨hu,fun t => hd _ (hv t) _ (flow_nonneg 0 _ hb t)
    (ho 0 _ _ le_rfl (flow_nonneg 0 _ hb _) t)⟩

end RenewableSelfRevision.Nonlinear
