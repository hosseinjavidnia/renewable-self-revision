import RenewableSelfRevision.Supply.Plant

noncomputable section
namespace RenewableSelfRevision.Supply.Menu
open Finset Real Entry Entry.Graph Filter Topology Euler Sparse
open scoped Classical
variable {S E A J X : Type} [Fintype X] [Fintype E] {M : Menu S E A J}
  {D : Set E} {x : E → ℝ} {a : S → A} {r : S} {c : E → ℕ} {N : ℕ} {L : M.UnitLaw X} {i j : X}

theorem merge (hd : D.Nonempty) (h : ∀ e ∈ D, ∃ y ∈ M.flows D, 0 < y e) :
    ∃ y ∈ M.flows D, ∀ e ∈ D, 0 < y e := by
  suffices hh : ∀ s : Finset E, ∃ y ∈ M.flows D, ∀ e ∈ s, e ∈ D → 0 < y e by
    obtain ⟨y,hy,hu⟩ := hh univ
    exact ⟨y,hy,fun e => hu _ (mem_univ e)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨e,he⟩ := hd
    obtain ⟨y,hy,_⟩ := h e he
    exact ⟨y,hy,by simp⟩
  | @insert e s _ ih =>
    obtain ⟨y,hy,hu⟩ := ih
    by_cases he : e ∈ D
    · obtain ⟨z,hz,hz'⟩ := h e he
      refine ⟨_,feasible_mix _ hy hz (a:=1/2) (b:=1/2) (by norm_num) (by norm_num) (by norm_num),?_⟩
      intro d hd' hd''
      rcases mem_insert.mp hd' with rfl|hs
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (hy.1.1.1 _))
          (mul_pos (by norm_num) hz')
      exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (hu _ hs hd''))
        (mul_nonneg (by norm_num) (hz.1.1.1 _))
    exact ⟨y,hy,fun d hd' hd'' => hu d ((mem_insert.mp hd').resolve_left
      (fun hh => he (hh ▸ hd''))) hd''⟩

namespace UnitLaw

def graph (L : M.UnitLaw X) : Matrix X X ℝ := Matrix.of fun i j => ∑ e, L.weight i e j

def internal (L : M.UnitLaw X) (o : X) :=
  {e | ∃ i ∈ component L.graph o, ∃ j ∈ component L.graph o, 0 < L.weight i e j}

def budget (L : M.UnitLaw X) (i : X) : J ⊕ S ⊕ S → ℝ :=
  Sum.elim (L.stock i) (Sum.elim (fun s => if L.mode i = s then 1 else 0)
    (fun s => -(if L.mode i = s then 1 else 0)))

theorem graph_iff : edge L.graph i j ↔ ∃ e, 0 < L.weight i e j := by
  change 0 < ∑ e, L.weight i e j ↔ _
  rw [sum_pos_iff_of_nonneg (fun e _ => L.nn i e j)]
  simp

omit [Fintype E] in
theorem book_all {e : E} (h : 0 < L.weight i e j) (t : J ⊕ S ⊕ S) :
    L.budget j t ≤ L.budget i t + M.data e t := by
  obtain ⟨hs,hd⟩ := L.faithful i e j h
  rcases t with t|t|t
  · exact L.book _ _ _ h t
  all_goals simp [budget,data,feature,diff,hs,hd]

theorem project {o : X} (h : reach L.graph i j)
    (hi : i ∈ component L.graph o) (hj : j ∈ component L.graph o) :
    ∃ w, M.toGraph.walk (L.mode i) (L.mode j) w ∧ (∀ e ∈ w, e ∈ L.internal o) ∧
      ∀ t, L.budget j t ≤ L.budget i t + mean M.data (count w) t := by
  induction h with
  | refl => exact ⟨[],walk.nil ..,by simp,by simp [mean,count,tally]⟩
  | @tail j k hij hjk ih =>
    have hj' : j ∈ component L.graph o := ⟨hi.1.trans hij,.head hjk hj.2⟩
    obtain ⟨w,hw,hv,hh⟩ := ih hj'
    obtain ⟨e,he⟩ := graph_iff.mp hjk
    obtain ⟨hs,hd⟩ := L.faithful j e k he
    refine ⟨w++[e],hw.join ⟨⟨hs,trivial⟩,hd⟩,?_,fun t => ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h|h
      · exact hv _ h
      rw [List.mem_singleton.mp h]
      exact ⟨j,hj',k,hj,he⟩
    have hu : mean M.data (count (w++[e])) t = mean M.data (count w) t + M.data e t := by
      simp [count_append,mean,count_cons,add_mul,sum_add_distrib,ite_mul,show count ([] : List E) = 0 by ext; simp [count,tally]]
    rw [hu,←add_assoc]
    exact (book_all he t).trans (add_le_add_right (hh t) _)

theorem mode_reachable (h : reach L.graph i j) :
    M.toGraph.reaches (L.mode i) (L.mode j) := by
  induction h with
  | refl => exact reaches.refl ..
  | @tail j k _ h ih =>
    obtain ⟨e,he⟩ := graph_iff.mp h
    obtain ⟨hs,hd⟩ := L.faithful j e k he
    exact ih.trans ⟨[e],⟨hs,trivial⟩,hd⟩

theorem linked (o : X) (L : M.UnitLaw X) : M.connected (L.internal o) := by
  rintro a b ⟨e,⟨i,hi,j,_,he⟩,ha⟩ ⟨f,⟨k,hk,l,_,hf⟩,hb⟩
  rw [←ha,←hb,(L.faithful i e j he).1,(L.faithful k f l hf).1]
  obtain ⟨w,hw,hh,_⟩ := project (component_reach hi hk) hi hk
  exact ⟨w,hw,hh⟩

theorem supported {o : X} {e : E} (h : e ∈ L.internal o) :
    ∃ y ∈ M.flows (L.internal o), 0 < y e := by
  obtain ⟨i,hi,j,hj,he⟩ := h
  obtain ⟨w,_,hv,hh⟩ := project (component_reach hj hi) hj hi
  let c := count (e::w)
  let N := ((e::w).length:ℝ)
  have hn : 0 < N := by simp [N]; positivity
  have hc : ∀ t, 0 ≤ mean M.data c t := by
    intro t
    have hu : mean M.data c t = mean M.data (count w) t + M.data e t := by
      simp [c,mean,count_cons,add_mul,sum_add_distrib,ite_mul]
    rw [hu]
    linarith only [book_all he t,hh t]
  have hs : ∀ a, a ∉ L.internal o → c a = 0 := by
    intro a ha
    refine le_antisymm (le_of_not_gt ?_) (count_nn _ _)
    intro hu
    rcases List.mem_cons.mp ((count_pos _ _).mp hu) with rfl|hw
    · exact ha ⟨i,hi,j,hj,he⟩
    exact ha (hv _ hw)
  refine ⟨fun a => c a / N,⟨⟨⟨fun _ => div_nonneg (count_nn ..) hn.le,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [←sum_div,count_sum]
    exact div_self hn.ne'
  · intro a ha
    simp [hs _ ha]
  · intro t
    change 0 ≤ mean M.data (fun a => c a / N) t
    simp only [mean,div_mul_eq_mul_div,←sum_div]
    exact div_nonneg (hc t) hn.le
  exact div_pos ((count_pos ..).mpr List.mem_cons_self) hn

theorem sector {o : X} (h : reach L.graph i o) (hd : (L.internal o).Nonempty) :
    M.Sector (L.mode i) (L.internal o) := by
  refine ⟨?_,linked o L,merge hd (fun _ => supported)⟩
  obtain ⟨e,he⟩ := hd
  obtain ⟨j,hj,k,hk,he'⟩ := he
  exact ⟨_,⟨e,⟨j,hj,k,hk,he'⟩,(L.faithful j e k he').1⟩,mode_reachable (h.trans hj.1)⟩

end UnitLaw
end RenewableSelfRevision.Supply.Menu
