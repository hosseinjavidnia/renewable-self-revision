import RenewableSelfRevision.HistoricalInformation.Margin
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Card

noncomputable section
namespace RenewableSelfRevision.HistoricalInformation
open Set
open scoped Classical
variable {H Q M : Type*} {v : H → Q → ℝ} {m : H → M} {γ ε : ℝ}

/-- The vertex map records the entire pre-query decision state.
A benchmark edge exists exactly when some challenge demands opposite answers. -/
def Proper (v : H → Q → ℝ) (γ : ℝ) (m : H → M) :=
  ∀ x y, m x = m y → ∀ q, v x q ≤ v y q + 2*γ

def Compares (v : H → Q → ℝ) (γ ε : ℝ) (m : H → M) (d : M → Q → ℚ → ℝ) :=
  ∀ x q (r : ℚ), (r:ℝ) ∈ Icc (0:ℝ) 1 →
    d (m x) q r ∈ Icc (0:ℝ) 1 ∧
    ((r:ℝ)+γ < v x q → 1-ε ≤ d (m x) q r) ∧
    (v x q + γ < r → d (m x) q r ≤ ε)

theorem colors (hγ : 0 ≤ γ) (he : ε ∈ Ico (0:ℝ) (1/2))
    (hv : ∀ x q, v x q ∈ Icc (0:ℝ) 1) :
    (∃ d, Compares v γ ε m d) ↔ Proper v γ m := by
  constructor
  · rintro ⟨d,hd⟩ x y hm q
    by_contra! h
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show v y q+γ < v x q-γ by linarith)
    have hq : (r:ℝ) ∈ Icc (0:ℝ) 1 :=
      ⟨by linarith [(hv y q).1], by linarith [(hv x q).2]⟩
    have hu := (hd x q r hq).2.1 (by linarith)
    rw [hm] at hu
    linarith [he.2,(hd y q r hq).2.2 hr]
  · intro hm
    let d := fun a q (r : ℚ) =>
      if ∃ y, m y = a ∧ (r:ℝ)+γ < v y q then (1:ℝ) else 0
    refine ⟨d,fun x q r _ => ?_⟩
    unfold d
    split
    · rename_i h
      obtain ⟨y,hy,hv⟩ := h
      exact ⟨⟨zero_le_one,le_rfl⟩,fun _ => by linarith [he.1],fun h => by
        linarith [hm y x hy q]⟩
    · rename_i h
      exact ⟨⟨le_rfl,zero_le_one⟩,fun h' => (h ⟨x,rfl,h'⟩).elim,fun _ => he.1⟩

theorem packed {n : ℕ} (h : Proper v γ m) (x : Fin n → H)
    (hh : ∀ a b, a ≠ b → ∃ q, 2*γ < |v (x a) q-v (x b) q|) :
    Function.Injective (fun i => m (x i)) := by
  intro a b hab
  by_contra he
  obtain ⟨q,hq⟩ := hh a b he
  exact hq.not_ge (abs_le.mpr ⟨by linarith [h _ _ (Eq.symm hab) q],
    by linarith [h _ _ hab q]⟩)

theorem bits {n b : ℕ} (x : Fin n → Fin b → Bool) (hx : Function.Injective x) :
    n ≤ 2^b := by simpa [Fintype.card_fun] using Fintype.card_le_of_injective x hx

theorem exact_decode (R : Set ℚ)
    (sep : ∀ x y q, v x q < v y q → ∃ r ∈ R, v x q < r ∧ (r:ℝ) < v y q)
    (d : M → Q → ℚ → Bool)
    (hd : ∀ x q, ∀ r ∈ R, (v x q < r → d (m x) q r = false) ∧
        ((r:ℝ) < v x q → d (m x) q r = true)) :
    ∃ read : M → Q → ℝ, ∀ x, read (m x) = v x := by
  have hh (x y : H) (h : m x = m y) (q : Q) : v y q ≤ v x q := by
    by_contra! he
    obtain ⟨r,hr,ha,hb⟩ := sep x y q he
    have ht := (hd x q r hr).1 ha
    rw [h,(hd y q r hr).2 hb] at ht
    contradiction
  let read := fun a => if h : ∃ y,m y = a then v h.choose else 0
  refine ⟨read,fun x => ?_⟩
  have h : ∃ y,m y = m x := ⟨x,rfl⟩
  rw [show read (m x) = v h.choose by simp [read,h]]
  exact funext fun q => le_antisymm (hh _ _ h.choose_spec.symm q) (hh _ _ h.choose_spec q)

variable {A O : Type*}
theorem update_iff [Nonempty M] (step : H → O → H) :
    (∃ f : M → O → M, ∀ x o, f (m x) o = m (step x o)) ↔
      ∀ x y, m x = m y → ∀ o, m (step x o) = m (step y o) := by
  constructor
  · rintro ⟨f,h⟩ x y he o
    rw [←h,he,h]
  · intro h
    let f := fun a o => if hx : ∃ y,m y = a then m (step hx.choose o) else Classical.arbitrary M
    refine ⟨f,fun x o => ?_⟩
    have hx : ∃ y,m y = m x := ⟨x,rfl⟩
    unfold f
    rw [dif_pos hx]
    exact h _ _ hx.choose_spec o

end RenewableSelfRevision.HistoricalInformation
