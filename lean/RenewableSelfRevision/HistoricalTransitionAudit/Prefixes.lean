import RenewableSelfRevision.HistoricalTransitionAudit.Counts

namespace RenewableSelfRevision.HistoricalTransitionAudit.Counts
open HistoricalDynamics.Token

def Live (x : Core) := 0 < x.e ∧ 0 < x.q

def Executes : Core → List Event → Core → Prop
  | x, [], y => x = y ∧ Live x
  | x, a::l, y => Allowed x a ∧ Executes (projected x a) l y

theorem join (x y : Core) (l r : List Event) :
    Executes x (l ++ r) y ↔ ∃ z, Executes x l z ∧ Executes z r y := by
  induction l generalizing x with
  | nil =>
    simp [Executes]
    intro h
    cases r with
    | nil => exact h.2
    | cons a t => exact ⟨h.1.1,h.1.2.1⟩
  | cons a l ih =>
    rw [List.cons_append,Executes,ih]
    simp only [Executes,and_assoc,exists_and_left]

theorem actual (x y : Core) (l : List Event) (h : Executes x l y) :
    y = l.foldl projected x ∧
    ∀ j a r, l=j++a::r → Allowed (j.foldl projected x) a := by
  induction l generalizing x with
  | nil => exact ⟨h.1.symm, by simp⟩
  | cons a l ih =>
    rw [Executes] at h
    refine ⟨(ih _ h.2).1,?_⟩
    intro j b r hj
    cases j with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at hj
      exact hj.1 ▸ h.1
    | cons b' j =>
      simp only [List.cons_append,List.cons.injEq] at hj
      rw [←hj.1]
      exact (ih _ h.2).2 j b r hj.2

theorem liftPath {x : Meter} (h : Bound x) {l : List Event} {y : Core}
    (hy : Executes x.toCore l y) :
    Bound (l.foldl physical x) ∧ Balanced x (l.foldl physical x) ∧
    (l.foldl physical x).toCore = y := by
  obtain ⟨he,hg⟩ := actual _ _ _ hy
  rw [he]
  exact congruent _ _ h hg

def matched (μ z n : ℕ) : List Event := List.replicate n (.step μ z z)

theorem hold (μ z n e q : ℕ) (hm : μ≤2) (he : μ<e) (hE : e≤12)
    (hq : 0<q) (hQ : q≤6) (y : Core) :
    Executes ⟨e,q,z⟩ (matched μ z n) y ↔
      y=⟨min 12 (e+n*(2-μ)),min 6 (q+n),z⟩ := by
  induction n generalizing e q with
  | zero =>
    simp [matched,Executes,Live,min_eq_right hE,min_eq_right hQ,show 0<e by omega,hq,eq_comm]
  | succ n ih =>
    unfold matched
    rw [List.replicate_succ,Executes]
    have ha : Allowed ⟨e,q,z⟩ (.step μ z z) := ⟨show 0<e by omega,hq,he⟩
    rw [and_iff_right ha]
    simp only [projected,if_true]
    unfold matched at ih
    rw [ih (min 12 (e-μ+2)) (min 6 (q+1)) (by omega) (by omega) (by omega) (by omega),Nat.succ_mul]
    rw [show min 12 (min 12 (e-μ+2) + n*(2-μ)) = min 12 (e + (n*(2-μ) + (2-μ))) by omega,
      show min 6 (min 6 (q+1)+n)=min 6 (q+(n+1)) by omega]

def epoch (p μ n : ℕ) (c z : Fin 3) : List Event :=
  .step (μ+price p c z) z z :: (matched μ z n ++ [.shock 4])

theorem debit (p μ n e q : ℕ) (c z : Fin 3) (hm : μ≤2) (hn : 3≤n)
    (hE : e≤12) (hq : 0<q) (hQ : q≤6) (y : Core) :
    Executes ⟨e,q,c⟩ (epoch p μ n c z) y ↔
      μ+price p c z<e ∧ y=⟨next p μ (n+1) e c z,min 6 (q+(n+1))-4,z⟩ := by
  unfold epoch
  rw [Executes]
  simp only [Allowed,projected,if_true]
  by_cases ha : μ+price p c z<e
  · have he : 0<e := by omega
    rw [and_iff_right ⟨he,hq,ha⟩,and_iff_right ha,join]
    simp only [hold μ z n (min 12 (e-(μ+price p c z)+2)) (min 6 (q+1)) hm (by omega) (by omega) (by omega) (by omega)]
    rw [exists_eq_left]
    simp only [Executes,Allowed,projected,Live,next,Nat.succ_mul]
    have hg : 0<min 12 (e-(μ+price p c z)+2)+n*(2-μ) := by omega
    rw [show min 12 (min 12 (e-(μ+price p c z)+2) + n*(2-μ)) =
        min 12 (e-price p c z + (n*(2-μ) + (2-μ))) by omega,
      show min 6 (min 6 (q+1)+n)=min 6 (q+(n+1)) by omega]

    constructor
    · exact fun h => h.2.1.symm
    · intro hy
      exact ⟨⟨by omega,by omega,by omega⟩,hy.symm, by omega,by omega⟩
  · simp [ha]

end RenewableSelfRevision.HistoricalTransitionAudit.Counts
