import RenewableSelfRevision.RobinPass.Formula
import RenewableSelfRevision.Join.Tubes

/-! The exact scalar reflected process from arbitrary starting deficit.
Time is real, observations are on a closed interval and the driving path
is centered at its own origin. -/
noncomputable section
namespace RenewableSelfRevision.RobinPass
open Wiener Coefficient LogConcave Service Upper MeasureTheory Filter Topology Set
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : E →L[ℝ] (Unit → ℝ)) {T S w : ℝ} (x : ℝ) (u v : C(ℝ≥0,E))

def position (t : ℝ) :=
  reflected x (uses (resources R) u t (.inr ())) (useHistory (resources R) u t (.inr ()))

theorem position_window (t : Time T) :
    position R x u t.val =
      reflectionAt (fun _ => x) (project R T (Join.centered T u)) t () := by
  have he : Set.range (fun s : Set.Iic t => project R T (Join.centered T u) s.val ()) =
      useHistory (resources R) u t.val (.inr ()) := by
    ext a
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨s.val.val,⟨s.val.property.1,s.property⟩,rfl⟩
    · rintro ⟨s,hs,rfl⟩
      let r : Time T := ⟨s,hs.1,hs.2.trans t.property.2⟩
      exact ⟨⟨r,show r ≤ t from hs.2⟩,rfl⟩
  rw [position,reflectionAt,he]
  rfl

theorem position_continuous (ht : 0 ≤ T) :
    Continuous (fun u => position R x u T) := by
  have he (v : C(ℝ≥0,E)) := position_window R x v (⟨T,ht,le_rfl⟩ : Time T)
  simp_rw [show ∀ v, position R x v T = _ from he]
  exact ((reflection_lipschitz (fun _ : Unit => x) (⟨T,ht,le_rfl⟩ : Time T) ()).continuous.comp
    ((project_continuous _ _).comp (Join.centered_continuous _)))

theorem position_nn (ht : 0 ≤ T) : 0 ≤ position R x u T :=
  reflected_nonneg (useHistory_bdd (resources R) u T _) ⟨T,right_mem_Icc.mpr ht,rfl⟩ _

theorem position_mono {y : ℝ} (h : x ≤ y) : position R x u T ≤ position R y u T :=
  reflected_mono (useHistory_bdd (resources R) u T _) h _

theorem position_offset (hx : 0 ≤ x) :
    position R x u T ≤ position R 0 u T + x := by
  have h := reflected_stability (useHistory_bdd (resources R) u T (.inr ()))
    (useHistory_bdd (resources R) u T (.inr ())) hx (le_refl (0:ℝ))
    (x:=x) (y:=0) (a:=uses (resources R) u T (.inr ())) (d:=uses (resources R) u T (.inr ()))
    (by simp) (by simp) (fun r hr => ⟨r,hr,by simp⟩)
  simpa only [zero_mul,mul_zero,add_zero] using h

theorem position_first {t : ℝ} (ht : t ≤ S) :
    position R x (splice S.toNNReal (u,v)) t = position R x u t := by
  have he (r : ℝ) (hr : r ∈ Icc 0 t) :
      uses (resources R) (splice S.toNNReal (u,v)) r (.inr ()) =
      uses (resources R) u r (.inr ()) := by simp [uses,splice_first u v (hr.2.trans ht)]
  have he' : useHistory (resources R) (splice S.toNNReal (u,v)) t (.inr ()) =
      useHistory (resources R) u t (.inr ()) := image_congr he
  simp [position,he',uses,splice_first u v ht]

theorem position_last (hs : 0 ≤ S) (ht : 0 ≤ T) :
    position R x (splice S.toNNReal (u,v)) (S+T) =
      position R (position R x u S) v T := by
  rw [position,useHistory_splice _ u v hs ht,show
      uses (resources R) (splice S.toNNReal (u,v)) (S+T) (.inr ()) =
      uses (resources R) u S (.inr ()) + uses (resources R) v T (.inr ()) by
        simp [uses,splice_last u v hs ht]]
  exact reflected_join (useHistory_bdd (resources R) u S _) (useHistory_bdd (resources R) v T _) _ _ _

def admissible (T w x : ℝ) (H : Set ℝ) :=
  {u : C(ℝ≥0,E) | (∀ t ∈ Icc 0 T, position R x u t ≤ w) ∧ position R x u T ∈ H}

theorem admissible_measurable (ht : 0 ≤ T) {H : Set ℝ} (hm : MeasurableSet H) :
    MeasurableSet (admissible R T w x H) := by
  have he : IsClosed {u | ∀ t ∈ Icc 0 T, position R x u t ≤ w} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun h =>
      isClosed_le (position_continuous R x h.1) continuous_const
  exact he.measurableSet.inter ((position_continuous R x ht).measurable hm)

theorem admissible_join (hs : 0 ≤ S) (ht : 0 ≤ T) {H K : Set ℝ}
    (hu : u ∈ admissible R S w x K)
    (hv : v ∈ admissible R T w (position R x u S) H) :
    splice S.toNNReal (u,v) ∈ admissible R (S+T) w x H := by
  refine ⟨fun t h => ?_,by rw [position_last R x u v hs ht]; exact hv.2⟩
  rcases le_total t S with ht'|ht'
  · rw [position_first R x u v ht']
    exact hu.1 t ⟨h.1,ht'⟩
  · have hn := sub_nonneg.mpr ht'
    rw [show t = S + (t-S) by ring,position_last R x u v hs hn]
    exact hv.1 _ ⟨hn,by linarith [h.2]⟩

end RenewableSelfRevision.RobinPass
