import RenewableSelfRevision.Exchange.Posterior
import RenewableSelfRevision.Exchange.History

noncomputable section
namespace RenewableSelfRevision.Exchange
open Filter Topology Set Real Finset
open scoped Classical
open Ledger

/-- A terminal mark is either a survival of the named arm or two failures. -/
def report (w : Bool → ℝ) : Option Bool → ℝ
  | none => (1-w true)*(1-w false)
  | some a => w a * (1-w (!a))

def diagLaw (r B C : ℕ) (u l h K : ℝ) (e : Bool) :=
  report (fun a => alive (high r B e) (low r e) r C u l h K (forced a))

def posterior (ρ : ℝ) (lik : Bool → ℝ) := ρ*lik true / avg ρ lik

variable {B r C : ℕ} {u l h K ρ : ℝ}

theorem diagnostics (hr : B < r) (hc : C ≤ B) (hK : 0 < K) (u l h : ℝ) (e : Bool) :
    let w := diagLaw r B C u l h K e
    w (some e) = factor u l h K ∧ w (some (!e)) = 0 ∧ w none = 1-factor u l h K ∧
    ∑ y, w y = 1 := by
  cases e <;> simp [diagLaw,report,forced_route hr hc hK,Fintype.sum_option]

theorem bayes (hr : B < r) (hc : C ≤ B)
    (hu : 0 < u) (hl : 0 ≤ l) (hh : 0 < h) (hK : 0 < K) (hp : ρ ∈ Ioo (0:ℝ) 1) :
    let w := fun y e => diagLaw r B C u l h K e y
    (∀ y, 0 < avg ρ (w y)) ∧ posterior ρ (w (some true)) = 1 ∧
    posterior ρ (w (some false)) = 0 ∧ posterior ρ (w none) = ρ := by
  intro w
  have ht := diagnostics hr hc hK u l h true
  have hn := diagnostics hr hc hK u l h false
  have hb : 0 < factor u l h K := (factor_mem hu hl hh hK).1
  have ha : 0 < 1-factor u l h K := sub_pos.mpr (factor_mem hu hl hh hK).2
  have hl' : 0 < ρ := hp.1
  have hu' : 0 < 1-ρ := sub_pos.mpr hp.2
  have hu₀ : avg ρ (w none) = 1-factor u l h K := by
    simp only [w,avg]
    rw [ht.2.2.1,hn.2.2.1]
    ring
  have hu₁ : avg ρ (w (some true)) = ρ*factor u l h K := by
    simp only [w,avg]
    rw [ht.1,show diagLaw r B C u l h K false (some true) = 0 from hn.2.1]
    ring
  have hu₂ : avg ρ (w (some false)) = (1-ρ)*factor u l h K := by
    simp only [w,avg]
    rw [hn.1,show diagLaw r B C u l h K true (some false) = 0 from ht.2.1]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · intro y
    cases y with
    | none => rwa [hu₀]
    | some a => cases a <;> simp only [hu₁,hu₂] <;> positivity
  · rw [posterior,hu₁,show w (some true) true = _ from ht.1,div_self (by positivity)]
  · rw [posterior,show w (some false) true = 0 from ht.2.1,mul_zero,zero_div]
  · rw [posterior,hu₀,show w none true = _ from ht.2.2.1,mul_div_cancel_right₀ _ ha.ne']

theorem preloaded (hc : C ≤ B) (hK : 0 < K) (u l h : ℝ) (r : ℕ) (a : Bool) :
    alive (3*r+B) r r C u l h K (forced a) = factor u l h K :=
  protected_survival hc hK u l h (forced a) r

theorem no_equalization (hr : B < r) (hc : C ≤ B)
    (hu : 0 < u) (hl : 0 ≤ l) (hh : 0 < h) (hK : 0 < K) (e : Bool) :
    let A := fun m a => alive (high r B m) (low r m) r C u l h K (forced a)
    A e e - A e (!e) > 0 ∧ A (!e) e - A (!e) (!e) < 0 := by
  have ht := (factor_mem hu hl hh hK).1
  cases e <;> simp [forced_route hr hc hK,ht]

end RenewableSelfRevision.Exchange

