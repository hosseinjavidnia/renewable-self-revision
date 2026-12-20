import RenewableSelfRevision.Airy.Chain

/-! The auxiliary scalar recursion is exactly Euler for the joint
invariance-principle path. Both directions use a fixed positive width
margin before passing to the weak limit. -/
noncomputable section
namespace RenewableSelfRevision.Airy
open Markov Markov.Law RobinPass Nonlinear Filter Set Topology Real
open scoped NNReal Classical

def drive (ℓ z x : ℝ) := ℓ*(1-x)+z
def field (ℓ z : ℝ) := plus (Leak.drain ℓ) (X z)
def node (d : ℝ → ℝ) (h x : ℝ) (w : List Bool) (j : ℕ) :=
  X ((w.take j).foldl (next d h) x)

variable {ℓ z a A B T x : ℝ} {w : List Bool} {j : ℕ} {d : ℝ → ℝ}

theorem field_lip (hl : 0 ≤ ℓ) (z : ℝ) : LipschitzWith ⟨ℓ,hl⟩ (field ℓ z) :=
  plus_lipschitz (Leak.drain_lip hl) _

theorem node_start (d : ℝ → ℝ) (h x : ℝ) (w : List Bool) : node d h x w 0 = X x := rfl

theorem stay_iff (d : ℝ → ℝ) (a h x : ℝ) (w : List Bool) :
    stay d a h x w ↔ ∀ j ≤ w.length, node d h x w j () ≤ a := by
  induction w generalizing x with
  | nil => simp [stay,node]; rfl
  | cons u v ih =>
    rw [stay,ih,List.length_cons]
    constructor
    · rintro ⟨hx,h⟩ (_|j) hj
      · exact hx
      · exact h j (Nat.le_of_succ_le_succ hj)
    intro hu
    exact ⟨hu 0 (Nat.zero_le _),fun j hj => hu (j+1) (Nat.succ_le_succ hj)⟩

theorem correction : Q.correct () Y = Y := by
  ext i u
  rw [correct,Subsingleton.elim (Q.dest i u) i,add_sub_cancel_right]

theorem node_euler (ht : 0 ≤ T) (hB : 0 < B) (hx : 0 ≤ x) (hw : w.length = horizon T B)
    (ℓ z : ℝ) : Euler (horizon T B) (field ℓ z) (clock ht B) id (readUse Q Y X () B w)
      (node (drive ℓ z) B⁻¹ x w) := by
  refine physical_euler Q Y X ht hB (fun _ => hx) ?_
  intro j hj
  have hj' : j < w.length := by rwa [hw]
  ext i
  simp only [node,readUse,partialSum,List.take_succ_eq_append_getElem hj',List.foldl_append,
    List.foldl_cons,List.foldl_nil,accumulated_append,accumulated,add_zero,
    Pi.sup_apply,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Pi.zero_apply,
    field,plus,Leak.drain,X,ContinuousLinearMap.pi_apply,ContinuousLinearMap.id_apply,
    smul_eq_mul,next,raw,drive]
  congr 1
  ring

def projected (T B : ℝ) (w : List Bool) :=
  Wiener.project X T (Q.scaledPath Y () T B w)

def inside (ℓ z a T : ℝ) := {w : Path Unit T | ‖flow (field ℓ z) 0 w‖ < a}

theorem inside_open (hl : 0 ≤ ℓ) (z a T : ℝ) : IsOpen (inside ℓ z a T) :=
  isOpen_lt (flow_path (field_lip hl z) 0).norm continuous_const

theorem coordinate_norm {u : Unit → ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a) (he : u () ≤ a) :
    ‖u‖ ≤ a := by
  refine (pi_norm_le_iff_of_nonneg ha).mpr fun i => ?_
  rw [Real.norm_of_nonneg (hu i)]
  exact he

theorem live_inside (ha : 0 < a) (he : a < A) (ℓ z T : ℝ) :
    live (field ℓ z) (Leak.box a) T 0 ⊆ inside ℓ z A T := by
  intro w hw
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ ha.le).mpr fun t => ?_) he
  exact coordinate_norm (hw t).1 ha.le ((hw t).2 ())

theorem inside_stay (hl : 0 ≤ ℓ) (ht : 0 ≤ T) (hA : 0 < A) (he : A < a) (z : ℝ) :
    ∀ᶠ B in atTop, ∀ w, w.length = horizon T B → projected T B w ∈ inside ℓ z A T →
      stay (drive ℓ z) a B⁻¹ 0 w := by
  have hu := physical_match Q () Y X ht (field_lip hl z) hA.le
    (lt_min (sub_pos.mpr he) one_pos) (min_le_right _ _)
  rw [correction] at hu
  filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with B h hB w hw hv
  have hy := node_euler ht hB le_rfl hw ℓ z
  have hh := h () w _ hy
  rw [node_start,map_zero] at hh
  change ‖flow (field ℓ z) 0 (projected T B w)‖ < A at hv
  have hn := hh (Or.inr fun t => (ContinuousMap.norm_coe_le_norm _ t).trans hv.le)
  rw [stay_iff,hw]
  intro j hj
  have hd := (dist_le_pi_dist _ _ ()).trans_lt (hn.1 j hj)
  have he' := (norm_le_pi_norm _ ()).trans_lt
    ((ContinuousMap.norm_coe_le_norm _ (clock ht B j)).trans_lt hv)
  rw [Real.dist_eq,lt_min_iff] at hd
  rw [Real.norm_eq_abs] at he'
  have hu' := (abs_lt.mp hd.1).2
  change node _ _ _ _ _ () - flow (field ℓ z) 0 (projected T B w) _ () < _ at hu'
  linarith [(abs_lt.mp he').2]

theorem stay_live (hl : 0 ≤ ℓ) (ht : 0 ≤ T) (ha : 0 < a) (he : a < A) (hx : 0 ≤ x) (z : ℝ) :
    ∀ᶠ B in atTop, ∀ w, w.length = horizon T B → stay (drive ℓ z) a B⁻¹ x w →
      projected T B w ∈ live (field ℓ z) (Leak.box A) T 0 := by
  have hu := physical_match Q () Y X ht (field_lip hl z) ha.le
    (lt_min (sub_pos.mpr he) one_pos) (min_le_right _ _)
  rw [correction] at hu
  filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with B h hB w hw hv
  rw [stay_iff,hw] at hv
  have hy := node_euler ht hB hx hw ℓ z
  have hh := h () w _ hy (Or.inl fun j hj => coordinate_norm (hy.nonneg hj) ha.le (hv j hj))
  rw [node_start] at hh
  intro t
  refine ⟨flow_nonneg _ _ (field_lip hl z) t,?_⟩
  have ho : Ordered (field ℓ z) := ordered_plus (Leak.drain_lip hl) (Leak.drain_ordered hl) _
  refine (ho 0 (X x) (projected T B w) le_rfl (fun _ => hx) t).trans ?_
  intro i
  cases i
  obtain ⟨j,hj,h'⟩ := hh.2.1 t
  have hd := (dist_le_pi_dist _ _ ()).trans_lt h'
  rw [Real.dist_eq,lt_min_iff] at hd
  have hv' := (abs_lt.mp hd.1).1
  change _ < node _ _ _ _ _ () - flow (field ℓ z) (X x) (projected T B w) t () at hv'
  change _ ≤ A
  linarith [hv j hj]

end RenewableSelfRevision.Airy
