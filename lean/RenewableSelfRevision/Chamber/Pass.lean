import RenewableSelfRevision.Chamber.Opening

/-! Promotion is an actual replacement of the role. The first
subsequent rebuild is unavoidable for any return with an intact kit. -/
noncomputable section
namespace RenewableSelfRevision.Chamber
open scoped Classical
variable {I J O : Type}
variable {C : Capacity I J} {p : Price I J O} {s : Step I J O}
  {x y : State I J} {w : List (Step I J O)}

def contains (f : Step I J O → ℕ) (u : List (Step I J O)) :=
  ∃ r ∈ u, f r = 1

theorem earliest (f : Step I J O → ℕ) (h : contains f w) :
    ∃ a r b, w = a ++ r :: b ∧ ¬ contains f a ∧ f r = 1 := by
  induction w with
  | nil => simp [contains] at h
  | cons s l ih =>
    by_cases hs : f s = 1
    · exact ⟨[],s,l,rfl,by simp [contains],hs⟩
    have hh : contains f l := by simpa [contains,hs] using h
    obtain ⟨a,r,b,ha,hb,hc⟩ := ih hh
    exact ⟨s::a,r,b,by rw [ha]; rfl,by simpa [contains,hs] using hb,hc⟩

theorem change_label (h : promoted s = 1) : ∃ i, s.e = .reaction (.promote i) := by
  obtain ⟨u,c,e⟩ := s
  cases e with
  | instruction => contradiction
  | reaction v =>
    cases v <;> first | exact ⟨_,rfl⟩ | contradiction

theorem restore_label (h : built s = 1) : s.e = .reaction .rebuild := by
  obtain ⟨u,c,e⟩ := s
  cases e with
  | instruction => contradiction
  | reaction v => cases v <;> first | rfl | contradiction

theorem need_rebuild (h : Steps C p x w y) (hx : x.kit = false) (hy : y.kit = true) :
    contains built w := by
  by_contra hb
  have he : tally built w = 0 := by
    clear h
    induction w with
    | nil => rfl
    | cons r l ih =>
      have hz : built r = 0 := by
        have hn : built r ≠ 1 := fun hh => hb ⟨r,List.mem_cons_self,hh⟩
        unfold built at hn ⊢
        split at hn <;> simp_all
      have hh := ih (fun ⟨s,hs,hb'⟩ => hb ⟨s,List.mem_cons_of_mem _ hs,hb'⟩)
      simp [tally,hz,show (l.map built).sum = 0 from hh]
  have hw := (four_ledgers h).2.2.1
  simp [hx,hy,he] at hw

theorem irreversible_boundary (h : Steps C p x w y)
    (hp : contains promoted w) (hy : y.kit = true) :
    ∃ a r b u v i, w = a ++ r :: (b ++ u :: v) ∧ ¬ contains promoted a ∧
      r.e = .reaction (.promote i) ∧ ¬ contains built b ∧ u.e = .reaction .rebuild ∧
      Steps C p x a r.src ∧ Enabled C p r ∧ Steps C p (out p r) b u.src ∧
      Enabled C p u ∧ Steps C p (out p u) v y := by
  obtain ⟨a,r,l,hw,hf,hr⟩ := earliest _ hp
  obtain ⟨i,hi⟩ := change_label hr
  subst w
  obtain ⟨z,ha,hz⟩ := h.split
  cases hz with
  | cons hpay ht =>
    have hk : (out p r).kit = false := by simp [out,hi,edit,react]
    obtain ⟨b,u,v,he,hb,hu⟩ := earliest _ (need_rebuild ht hk hy)
    subst l
    obtain ⟨z,hb',hz⟩ := ht.split
    cases hz with
    | cons hu' hv =>
      exact ⟨a,r,b,u,v,i,rfl,hf,hi,hb,restore_label hu,ha,hpay,hb',hu',hv⟩

end RenewableSelfRevision.Chamber
