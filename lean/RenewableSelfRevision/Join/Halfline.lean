import RenewableSelfRevision.Join.Open
import RenewableSelfRevision.Coefficient.Physical

/-! Compact-window tests in half-line coordinates, centered so all
concatenation identities hold pointwise on the full product space. -/
noncomputable section
namespace RenewableSelfRevision.Join
open Markov.Law Coefficient LogConcave Wiener Set
open scoped NNReal
variable {I F E : Type*} [Fintype F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : I ⊕ F → E →L[ℝ] ℝ)
  {A : Submodule ℝ (I → ℝ)} {S T δ : ℝ} (x : I → ℝ)
  (u : Offset A F δ) (w v : C(ℝ≥0,E))

def centered (T : ℝ) (w : C(ℝ≥0,E)) : C(Wiener.Time T,E) :=
  ⟨fun t => w t.val.toNNReal - w 0,by fun_prop⟩

omit [InnerProductSpace ℝ E] in
theorem centered_eq (hw : w 0 = 0) :
    centered T w = Wiener.restrictPath T w := by
  ext t
  simp [centered,hw,Real.toNNReal_of_nonneg t.property.1,Wiener.restrictPath,timePoint]

def trajectory (t : ℝ) : I ⊕ F → ℝ
  | .inl i => start x u (.inl i) + uses R w t (.inl i)
  | .inr j => reflected (slack u j) (uses R w t (.inr j)) (useHistory R w t (.inr j))

theorem state_centered (t : Wiener.Time T) :
    state R x u (centered T w) t = trajectory R x u w t.val := by
  funext k
  cases k with
  | inl i => rfl
  | inr j =>
    have e : Set.range (fun s : Set.Iic t =>
        Wiener.project (free R) T (centered T w) s.val j) = useHistory R w t.val (.inr j) := by
      ext a
      constructor
      · rintro ⟨s,rfl⟩
        exact ⟨s.val.val,⟨s.val.property.1,s.property⟩,rfl⟩
      · rintro ⟨s,hs,rfl⟩
        let r : Wiener.Time T := ⟨s,hs.1,hs.2.trans t.property.2⟩
        exact ⟨⟨r,show r ≤ t from hs.2⟩,rfl⟩
    rw [state,freePath,reflectionAt,e]
    rfl

omit [Fintype F] in
theorem trajectory_first {t : ℝ} (ht : t ≤ S) :
    trajectory R x u (splice S.toNNReal (w,v)) t = trajectory R x u w t := by
  funext k
  have he (r : ℝ) (hr : r ∈ Icc 0 t) :
      uses R (splice S.toNNReal (w,v)) r k = uses R w r k := by
    simp [uses,splice_first w v (hr.2.trans ht)]
  have he' : useHistory R (splice S.toNNReal (w,v)) t k = useHistory R w t k :=
    image_congr he
  cases k <;> simp [trajectory,he',uses,splice_first w v ht]

omit [Fintype F] in
theorem trajectory_force (hs : 0 ≤ S) (ht : 0 ≤ T) (i : I) :
    trajectory R x u (splice S.toNNReal (w,v)) (S+T) (.inl i) =
      trajectory R x u w S (.inl i) + uses R v T (.inl i) := by
  simp [trajectory,uses,splice_last w v hs ht,add_assoc]

omit [Fintype F] in
theorem trajectory_free (hs : 0 ≤ S) (ht : 0 ≤ T) (j : F) :
    trajectory R x u (splice S.toNNReal (w,v)) (S+T) (.inr j) =
      reflected (trajectory R x u w S (.inr j)) (uses R v T (.inr j))
        (useHistory R v T (.inr j)) := by
  rw [trajectory,useHistory_splice R w v hs ht,show
      uses R (splice S.toNNReal (w,v)) (S+T) (.inr j) =
      uses R w S (.inr j) + uses R v T (.inr j) by simp [uses,splice_last w v hs ht]]
  exact reflected_join (useHistory_bdd R w S _) (useHistory_bdd R v T _) _ _ _

omit [Fintype F] in
theorem trajectory_free_nn (ht : 0 ≤ T) (j : F) :
    0 ≤ trajectory R x u w T (.inr j) :=
  reflected_nonneg (useHistory_bdd R w T _) ⟨T,right_mem_Icc.mpr ht,rfl⟩ _

omit [Fintype F] in
theorem trajectory_free_bound (hd : 0 ≤ δ) (t : ℝ) (j : F) :
    trajectory R x u w t (.inr j) ≤ mixedPath x (uses R w) t (.inr j) + δ := by
  have h := reflected_stability (useHistory_bdd R w t (.inr j))
    (useHistory_bdd R w t (.inr j)) hd (le_refl (0:ℝ))
    (x:=slack u j) (y:=0) (a:=uses R w t (.inr j)) (d:=uses R w t (.inr j))
    (by simpa using (slack_bounds u j).2) (by simp) (fun r hr => ⟨r,hr,by simp⟩)
  simpa only [zero_mul,mul_zero,add_zero] using h

end RenewableSelfRevision.Join
