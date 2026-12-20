import RenewableSelfRevision.Nonlinear.Flow

/-! Exact restart at the current deficit. The proof splits the integral
and all prefix ranges at the same instant, including that instant on both
sides. No independence or probabilistic assertion is used. -/
noncomputable section
namespace RenewableSelfRevision.Nonlinear
open Wiener Coefficient Set Real intervalIntegral
open scoped NNReal Classical
variable {κ : Type*} [Fintype κ] {T U : ℝ}
  (a : Time T) (ha : a.val+U ≤ T) (x : κ → ℝ) (w y : Path κ T)

def index (a : Time T) (ha : a.val+U ≤ T) (s : Time U) : Time T :=
  ⟨a.val+s.val,add_nonneg a.property.1 s.property.1,(add_le_add_left s.property.2 _).trans ha⟩

def piece (a : Time T) (ha : a.val+U ≤ T) (w : Path κ T) : Path κ U :=
  ⟨fun s => w (index a ha s),by unfold index; fun_prop⟩

omit [Fintype κ] in
theorem piece_apply (s : Time U) : piece a ha w s = w (index a ha s) := rfl

omit [Fintype κ] in
theorem piece_zero (hU : 0 ≤ U) : extend (piece a ha w) 0 = w a := by
  rw [extend_mem _ 0 ⟨le_rfl,hU⟩,piece_apply]
  exact congrArg w (Subtype.ext (add_zero _))

omit [Fintype κ] in
theorem piece_diff (s : Time U) :
    center (piece a ha w) s = w (index a ha s) - w a := by
  rw [center_apply,piece_apply,piece_zero _ _ _ (s.property.1.trans s.property.2)]

omit [Fintype κ] in
theorem split_range (s : Time U) (j : κ) :
    Set.range (fun r : Set.Iic (index a ha s) => w r.val j) =
      Set.range (fun r : Set.Iic a => w r.val j) ∪
      (fun p => w a j + p) '' Set.range (fun r : Set.Iic s => center (piece a ha w) r.val j) := by
  ext z
  constructor
  · rintro ⟨r,rfl⟩
    rcases le_total r.val a with h | h
    · exact Or.inl ⟨⟨r.val,h⟩,rfl⟩
    · have h1 : 0 ≤ r.val.val-a.val := sub_nonneg.mpr h
      have h2 : r.val.val-a.val ≤ s.val :=
        sub_le_iff_le_add'.mpr (show r.val.val ≤ a.val+s.val from r.property)
      let t : Time U := ⟨_,h1,h2.trans s.property.2⟩
      have he : index a ha t = r.val := Subtype.ext (add_sub_cancel ..)
      refine Or.inr ⟨_,⟨⟨t,h2⟩,rfl⟩,?_⟩
      change w a j + center (piece a ha w) t j = _
      rw [piece_diff,he,Pi.sub_apply,add_sub_cancel]
  · rintro (⟨r,rfl⟩|⟨_,⟨r,rfl⟩,rfl⟩)
    · exact ⟨⟨r.val,mem_Iic.mpr (le_trans r.property (show a ≤ index a ha s from
        le_add_of_nonneg_right s.property.1))⟩,rfl⟩
    · refine ⟨⟨index a ha r.val,mem_Iic.mpr (show index a ha r.val ≤ index a ha s from
        add_le_add_left (show r.val.val ≤ s.val from r.property) _)⟩,?_⟩
      change w (index a ha r.val) j = w a j + center (piece a ha w) r.val j
      rw [piece_diff,Pi.sub_apply,add_sub_cancel]

theorem reflect_piece :
    piece a ha (reflect x w) = reflect (reflect x w a) (center (piece a ha w)) := by
  ext t j
  change reflected _ (w (index a ha t) j) (Set.range (fun r : Set.Iic (index a ha t) =>
    w r.val j)) = _
  rw [split_range]
  have e : w (index a ha t) j = w a j + center (piece a ha w) t j := by
    rw [piece_diff,Pi.sub_apply,add_sub_cancel]
  exact (congrArg (fun z => reflected (x j) z _) e).trans
    (reflected_join (prefix_bounded w a j) (prefix_bounded (center (piece a ha w)) t j) _ _ _)

variable {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0}

theorem integral_piece (hb : Continuous b) (t : Time U) :
    integ b (piece a ha y) t = integ b y (index a ha t) - integ b y a := by
  simp only [integ_apply _ _ hb]
  have hf : Continuous (fun r => b (extend y r)) := hb.comp (extend y).continuous
  change _ = (∫ r in (0:ℝ)..a.val+t.val, b (extend y r)) - _
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable 0 a.val)
    (hf.intervalIntegrable _ _),add_sub_cancel_left]
  have h := integral_comp_add_left (a:=(0:ℝ)) (b:=t.val)
    (fun r => b (extend y r)) a.val
  rw [add_zero] at h
  refine Eq.trans (integral_congr ?_) h
  intro r hr
  rw [uIcc_of_le t.property.1] at hr
  have he : r ∈ Icc 0 U := ⟨hr.1,hr.2.trans t.property.2⟩
  have he' : a.val+r ∈ Icc 0 T := (index a ha ⟨r,he⟩).property
  dsimp only
  rw [extend_mem _ _ he,extend_mem _ _ he']
  rfl

theorem driver_piece (hb : Continuous b) :
    center (piece a ha (center w+integ b y)) = center (piece a ha w) + integ b (piece a ha y) := by
  apply ContinuousMap.ext
  intro t
  rw [piece_diff,ContinuousMap.add_apply,ContinuousMap.add_apply,center_apply,center_apply,
    ContinuousMap.add_apply,piece_diff,integral_piece _ _ _ hb]
  abel

theorem flow_piece (hb : LipschitzWith K b) :
    piece a ha (flow b x w) = flow b (flow b x w a) (piece a ha w) := by
  apply flow_unique _ _ _ hb
  have e := reflect_piece a ha x (center w + integ b (flow b x w))
  rw [← flow_eq x w hb,driver_piece a ha w _ hb.continuous] at e
  exact e.symm

end RenewableSelfRevision.Nonlinear
