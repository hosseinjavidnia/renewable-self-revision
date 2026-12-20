import RenewableSelfRevision.HistoricalGradientAudit.Record
import RenewableSelfRevision.HistoricalCore.S012_007_010

noncomputable section
namespace RenewableSelfRevision.HistoricalGradientAudit.Ledger
open RenewableSelfRevision.HistoricalFormation.Guard
variable {x y : State} {p z : Bool}

open RenewableSelfRevision.Predictor (flow)

/-- The only eligible point for a regime z is its aligned core.
    None requests a switch. Some x requests repair after diagnostic x. -/
def system (p : Bool) (t : ℝ) : HistoricalCore.Test Bool (Option Node) where
  eligible := Set.univ
  ask z a := match a with
    | none => True
    | some i => Damage z i.val
  step z a w := match a with
    | none => w = !z ∧ 0 < flow (generator p (!z)) t (node (core z)) (node (core (!z)))
    | some i => w = z ∧ 0 < flow (generator p z) t i (node (core z))

theorem everywhere {t : ℝ} (p : Bool) :
    (system p t).feasible Set.univ ↔ certified p t := by
  constructor
  · intro h z
    have hu := (h (show z ∈ Set.univ from trivial)).2
    constructor
    · intro x hx
      have he : (node x).val = x :=
        node_val (by have := (diagnosticBalance hx).2.1; omega)
      obtain ⟨_,_,_,hr⟩ := hu (some (node x)) (show Damage z (node x).val by rwa [he])
      exact hr
    obtain ⟨_,_,_,hr⟩ := hu none trivial
    exact hr
  intro h z _
  refine ⟨trivial,?_⟩
  rintro (_|i) ha
  · exact ⟨!z,trivial,rfl,(h z).2⟩
  have he := (h z).1 i.val ha
  rw [show node i.val = i from Subtype.ext (node_val i.property)] at he
  exact ⟨z,trivial,rfl,he⟩

theorem computed {t : ℝ} (ht : 0 < t) (p z : Bool) :
    z ∈ (system p t).core ↔ p = true := by
  rw [(system p t).greatest]
  constructor
  · rintro ⟨C,hz,hc⟩
    have hu : C = Set.univ := by
      obtain ⟨w,hw,he,_⟩ := (hc hz).2 none trivial
      change w = !z at he
      subst w
      apply Set.eq_univ_of_forall
      intro i
      cases z <;> cases i <;> first | exact hz | exact hw
    rw [hu,everywhere] at hc
    exact (positiveWindow ht p).mp hc
  intro hp
  exact ⟨Set.univ,trivial,(everywhere p).mpr ((positiveWindow ht p).mpr hp)⟩

theorem noNetRule {t : ℝ} (ht : 0 < t) (z : Bool) :
    ¬∃ f : (Bool → Node → Node → Row) → Prop, ∀ p, f (record p) ↔ z ∈ (system p t).core := by
  rintro ⟨f,h⟩
  exact underdetermined ht ⟨f,fun p =>
    (h p).trans ((computed ht p z).trans (positiveWindow ht p).symm)⟩

end RenewableSelfRevision.HistoricalGradientAudit.Ledger
