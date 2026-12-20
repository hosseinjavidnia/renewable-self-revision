import RenewableSelfRevision.Boundary.Response

/-! A rank labels the unrolled operations. An input source includes
every inherited or externally provided difference. -/
noncomputable section
namespace RenewableSelfRevision.Boundary

structure Network (V : Type*) where
  edge : V → V → Prop
  rank : V → ℕ
  order : ∀ i j, edge i j → rank i < rank j
  source : Set V

namespace Network
open Relation MeasureTheory

variable {V : Type*} (N : Network V) (J : V → V → Prop)

def afterCut (u v : V) := N.edge u v ∧ ¬J u v

def bypass (v : V) := ∃ i ∈ N.source, ReflTransGen (N.afterCut J) i v

variable {X : V → Type*} (u w : ∀ i, X i)

/-- Two evaluations of the same network with matched private seeds.
Only the enumerated inputs may change independently. -/
def localLaw := ∀ v, v ∉ N.source → (∀ i, N.edge i v → u i = w i) → u v = w v

def transmitted (v : V) :=
  ∃ i j, N.edge i j ∧ J i j ∧ u i ≠ w i ∧ u j ≠ w j ∧ ReflTransGen (N.afterCut J) j v

theorem trace (h : N.localLaw u w) {v : V} (hd : u v ≠ w v) :
    N.bypass J v ∨ N.transmitted J u w v := by
  generalize he : N.rank v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v ∈ N.source
    · exact .inl ⟨v,hv,.refl⟩
    have hh : ∃ i, N.edge i v ∧ u i ≠ w i := by
      by_contra! h'
      exact hd (h v hv h')
    obtain ⟨i,hi,hu⟩ := hh
    by_cases hc : J i v
    · exact .inr ⟨i,v,hi,hc,hu,hd,.refl⟩
    have ht : N.afterCut J i v := ⟨hi,hc⟩
    rcases ih (N.rank i) ((N.order i v hi).trans_eq he) hu rfl with
      ⟨z,hz,hp⟩|⟨a,b,ha,hb,hx,hy,hp⟩
    · exact .inl ⟨z,hz,hp.tail ht⟩
    exact .inr ⟨a,b,ha,hb,hx,hy,hp.tail ht⟩

theorem disconnected (h : N.localLaw u w) {v : V} (hb : ¬N.bypass J v)
    (hj : ∀ i j, N.edge i j → J i j → u i = w i) : u v = w v := by
  by_contra hd
  obtain ⟨i,j,hi,hj',hn,_⟩ := (N.trace J u w h hd).resolve_left hb
  exact hn (hj i j hi hj')

theorem causal {A Ω : Type*} [Fintype A] [Nonempty A] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (C : Ceiling A) {a b : Ω → Option A}
    {s δ β : ℝ} {R : Set Ω} (hs : s ≤ δ + C.U + (C.V-C.U)*μ.real (splitEvent a b))
    (hR : μ.real R ≤ β) (hV : C.U < C.V) (v : V) (hb : ¬N.bypass J v)
    (left right : Ω → ∀ i, X i) (hl : ∀ ω ∉ R, N.localLaw (left ω) (right ω))
    (hd : ∀ ω ∈ splitEvent a b, left ω v ≠ right ω v) :
    max 0 ((s-C.U-δ)/(C.V-C.U) - β) ≤
      μ.real {ω | ω ∈ splitEvent a b ∧ N.transmitted J (left ω) (right ω) v} := by
  refine C.through hV hs ?_ hR
  intro ω hω
  by_cases hr : ω ∈ R
  · exact .inl hr
  exact .inr ⟨hω,(N.trace J _ _ (hl ω hr) (hd _ hω)).resolve_left hb⟩

end Network
end RenewableSelfRevision.Boundary
