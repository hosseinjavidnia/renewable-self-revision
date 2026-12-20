import RenewableSelfRevision.NonlinearBlock.Align
import RenewableSelfRevision.Nonlinear.Pressure
import RenewableSelfRevision.Upper.Order

/-! Any actual uninterrupted segment of a successful path has a
nonnegative inherited deficit. Starting the continuous comparison from
zero only relaxes the restriction. -/
noncomputable section
namespace RenewableSelfRevision.NonlinearBlock
open Markov Markov.Law Wiener Nonlinear Set Filter Topology MeasureTheory
open scoped NNReal Classical RealInnerProductSpace
variable {κ ι S A E V : Type*} [Fintype κ] [Fintype ι] [Fintype S] [Fintype A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (Q : Law S A) (o : S) (Y : S → A → E) (X : E →L[ℝ] (κ → ℝ))
  {b : (κ → ℝ) → (κ → ℝ)} {K : ℝ≥0} {G : Set (κ → ℝ)}
  {T B γ d ε : ℝ} {w : List A} {x : κ → ℝ} {i : S}

def outer (b : (κ → ℝ) → (κ → ℝ)) (G : Set (κ → ℝ)) (T : ℝ) :=
  {p : ℝ × C(Wiener.Time T,E) | ∀ t, ((0:κ → ℝ) ⊔
    (flow b 0 (project X T p.2) t - fun _ => p.1)) ∈ G}

theorem closed (hb : LipschitzWith K b) (hc : IsClosed G) :
    IsClosed (outer X b G T) := by
  rw [outer,setOf_forall]
  refine isClosed_iInter fun t => hc.preimage ?_
  have h := (continuous_eval_const t).comp
    ((flow_path (T:=T) hb 0).comp ((project_continuous X T).comp (continuous_snd (X:=ℝ))))
  apply continuous_pi
  intro j
  exact continuous_const.max (((continuous_apply j).comp h).sub continuous_fst)

theorem at_zero (hb : LipschitzWith K b) (w : C(Wiener.Time T,E)) :
    (0,w) ∈ outer X b G T ↔ project X T w ∈ live b G T 0 := by
  have he : (fun _ : κ => (0:ℝ)) = 0 := rfl
  simp only [outer,mem_setOf_eq,he,sub_zero,sup_eq_right.mpr (flow_nonneg _ _ hb _),live]

variable (R : Book S A κ)
def possible (G : Set (κ → ℝ)) (B e : ℝ) (i : S) (w : List A) :=
  ∃ x, 0 ≤ x ∧ ∀ p ∈ visits Q R B i x w, ∃ y ∈ G, dist p y ≤ e

omit [Fintype S] in
theorem segment (u v w : List A) (ha : possible Q R G B ε i (u++v++w)) :
    possible Q R G B ε (Q.last i u) v := by
  obtain ⟨x,hx,h⟩ := ha
  refine ⟨_,final_nn Q R B i hx u,fun p hp => h _ ?_⟩
  rw [visits_join,visits_join]
  exact Or.inl (Or.inr hp)

theorem outer_inclusion (hb : LipschitzWith K b) (ho : Nonlinear.Ordered b)
    (hg : Domain G) (hn : ∀ x ∈ G, 0 ≤ x) (hR : Tracks Q o Y X R b)
    (ht : 0 < T) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ B in atTop, ∀ i w, w.length = horizon T B →
      possible Q R G B (e B) i w →
        (η B,Q.scaledPath (Q.correct o Y) i T B w) ∈ outer X b G T := by
  obtain ⟨M,hM⟩ := hg.compact.isBounded.exists_norm_le
  obtain ⟨d,hd,hc⟩ := matching Q o Y X R hb hR ht (by positivity : 0 ≤ |M|+1)
  refine ⟨fun B => d B + e B,by simpa using hd.add he,?_⟩
  filter_upwards [hc,he.eventually_le_const zero_lt_one] with B hcB heB i w hw ha t
  obtain ⟨x,hx,h⟩ := ha
  have hu : ∀ p ∈ visits Q R B i x w, ‖p‖ ≤ |M|+1 := by
    intro p hp
    obtain ⟨y,hy,hy'⟩ := h p hp
    have hh := norm_le_norm_add_norm_sub y p
    rw [← dist_eq_norm_sub,dist_comm] at hh
    exact hh.trans (add_le_add ((hM y hy).trans (le_abs_self _)) (hy'.trans heB))
  obtain ⟨p,hp,hp'⟩ := (hcB.2 i w hw x hx (Or.inl hu)).2.1 t
  obtain ⟨y,hy,hy'⟩ := h p hp
  apply hg.down _ hy _ le_sup_left
  apply sup_le
  · exact hn _ hy
  intro j
  have hh := (abs_le.mp (Nonlinear.coord hp'.le j)).1
  have hh' := (abs_le.mp (Nonlinear.coord hy' j)).2
  have hh'' := ho 0 x (target Q o Y X T B i w) le_rfl hx t j
  change flow b 0 (target Q o Y X T B i w) t j - (d B+e B) ≤ y j
  linarith

end RenewableSelfRevision.NonlinearBlock
