import RenewableSelfRevision.Chamber.Pass

/-! No second substitution can hide inside the interval between a
promotion and its first rebuild. The successor itself has to pay. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}

theorem until_rebuild (h : Steps C p x w y) (hx : x.kit = false)
    (hy : Live C y) (hb : ¬ contains built w) :
    y.active = x.active ∧ y.kit = false ∧ ¬ contains promoted w := by
  induction h with
  | nil => simp [contains,hx]
  | @cons r l z ok ht ih =>
    have hh : ¬ contains built l := fun ⟨s,hs,he⟩ =>
      hb ⟨s,List.mem_cons_of_mem _ hs,he⟩
    have hn : built r ≠ 1 := fun he => hb ⟨r,List.mem_cons_self,he⟩
    have hl : Live C (out p r) := by
      by_contra he
      rw [(no_post_failure ht he).2] at he
      exact he hy
    have hp : promoted r ≠ 1 := by
      intro he
      obtain ⟨i,hi⟩ := change_label he
      have ha := ok.enabledFrom
      simp [hi,enabled,guard,hx] at ha
    have he : (out p r).active = r.src.active ∧ (out p r).kit = false := by
      have hv := hl.1
      obtain ⟨u,c,e⟩ := r
      cases e with
      | instruction => exact ⟨rfl,hx⟩
      | reaction a =>
        change u.kit = false at hx
        cases a <;> first | exact ⟨rfl,hx⟩ | exact ⟨rfl,rfl⟩ | contradiction
    obtain ⟨ha,hk,hm⟩ := ih he.2 hy hh
    exact ⟨ha.trans he.1,hk,by simpa [contains,hp] using hm⟩

theorem successor (h : Steps C p x w y) (hp : contains promoted w) (hy : y.kit = true) :
    ∃ a r b u v i, w = a ++ r :: (b ++ u :: v) ∧ ¬ contains promoted a ∧
      r.e = .reaction (.promote i) ∧ r.src.spare = some i ∧ r.src.kit = true ∧
      (out p r).active = some i ∧ (out p r).spare = none ∧ (out p r).kit = false ∧
      ¬ contains built b ∧ ¬ contains promoted b ∧
      u.e = .reaction .rebuild ∧ u.c = i ∧ (out p u).active = some i ∧
      (out p u).kit = true ∧ (out p u).trial = 0 ∧
      (out p u).work + p.rebuild + p.erase = u.src.work ∧
      Steps C p x a r.src ∧ Enabled C p r ∧ Steps C p (out p r) b u.src ∧
      Enabled C p u ∧ Steps C p (out p u) v y := by
  obtain ⟨a,r,b,u,v,i,hw,ha,hr,hb,hu,hpre,hp',hm,he,ht⟩ := irreversible_boundary h hp hy
  have hp0 : r.src.spare = some i ∧ r.src.kit = true := by
    have := hp'.enabledFrom
    rwa [hr,enabled,guard] at this
  have hr0 : (out p r).active = some i ∧ (out p r).spare = none ∧ (out p r).kit = false := by
    simp [out,hr,edit,react]
  obtain ⟨hc,_,hx⟩ := until_rebuild hm hr0.2.2 he.live hb
  have hci := hc.trans hr0.1
  have hi := Option.some.inj (he.token.symm.trans hci)
  have hg := he.funded
  rw [hu,cost,fee] at hg
  refine ⟨a,r,b,u,v,i,hw,ha,hr,hp0.1,hp0.2,hr0.1,hr0.2.1,hr0.2.2,hb,hx,hu,hi,
    ?_,?_,?_,?_,hpre,hp',hm,he,ht⟩
  · simp [out,hu,edit,react,hci]
  · simp [out,hu,edit,react]
  · simp [out,hu,edit,react]
  simp only [out,hu,cost,fee,input]
  omega

end RenewableSelfRevision.Chamber
