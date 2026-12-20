import RenewableSelfRevision.HistoricalTransitionAudit.Funding

namespace RenewableSelfRevision.HistoricalTransitionAudit.Counts
open HistoricalDynamics.Token

def response (p μ : ℕ) (x : Core) (bits : Bool × Bool) : List Event :=
  if bits.1 then
    if μ+p<x.e then [.step (μ+p) 2 2] else [.step μ x.c 2]
  else [.step (μ+2) 1 2,.step (μ+2) 2 2]

def record (p μ : ℕ) (x : Core) := viability p μ 0 x.e x.q

def saved (p μ : ℕ) (x : Core) (bits : Bool × Bool) :=
  ∀ n : ℕ, ∃ y, Executes x (response p μ x bits ++ matched μ 2 n) y

def Outcome (p μ : ℕ) (A B : Core) :=
  record p μ A=(false,true) ∧ record p μ B=(true,false) ∧
  saved p μ A (record p μ A) ∧ saved p μ B (record p μ B) ∧
  (∃ x, Executes A (response p μ A (record p μ B)) x ∧ x.c=0 ∧
    record p μ x = (false,false)) ∧
  (∀ y, ¬Executes B (response p μ B (record p μ A)) y)

theorem safe (μ e q : ℕ) (hm : μ≤2) (he : μ<e) (hE : e≤12)
    (hq : 0<q) (hQ : q≤6) (n : ℕ) :
    ∃ y, Executes ⟨e,q,2⟩ (matched μ 2 n) y := by
  exact ⟨_,(hold _ _ _ _ _ hm he hE hq hQ _).2 rfl⟩

theorem swap (p μ : ℕ) (h : p=6 ∧ μ=0 ∨ p=7 ∧ μ=1) :
    Outcome p μ ⟨p+μ,2,0⟩ ⟨p+μ+1,1,0⟩ := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine ⟨rfl,rfl,?_,?_,⟨⟨5,1,0⟩,?_,rfl,rfl⟩,?_⟩
    · intro n
      obtain ⟨y,h⟩ := safe 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) n
      exact ⟨y,⟨by decide,by decide,show 2<6 by decide⟩,
        ⟨by decide,by decide,show 2<3 by decide⟩,h⟩
    · intro n
      obtain ⟨y,h⟩ := safe 0 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) n
      exact ⟨y,⟨by decide,by decide,show 6<7 by decide⟩,h⟩
    · repeat' constructor
    · intro y h
      have hh : 0 < (0:ℕ) := h.2.1.2.1
      omega
  · refine ⟨rfl,rfl,?_,?_,⟨⟨6,1,0⟩,?_,rfl,rfl⟩,?_⟩
    · intro n
      obtain ⟨y,h⟩ := safe 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) n
      exact ⟨y,⟨by decide,by decide,show 3<8 by decide⟩,
        ⟨by decide,by decide,show 3<4 by decide⟩,h⟩
    · intro n
      obtain ⟨y,h⟩ := safe 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) n
      exact ⟨y,⟨by decide,by decide,show 8<9 by decide⟩,h⟩
    · repeat' constructor
    · intro y h
      have hh : 0 < (0:ℕ) := h.2.1.2.1
      omega

theorem erased (e q : ℕ) (h : (viability 6 1 0 e q).2 = true) :
    (viability 6 1 0 e q).1 = true := by
  simp [viability] at *
  omega

end RenewableSelfRevision.HistoricalTransitionAudit.Counts
