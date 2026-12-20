import RenewableSelfRevision.HistoricalInformation.Comparison

noncomputable section
namespace RenewableSelfRevision.HistoricalBasal.Canon
open HistoricalInformation
variable {H A Q O M : Type*}

structure Controlled (H A Q : Type*) where
  read : H → Q → ℝ
  active : A → Q
  prepend : A → Q → Q
  step : H → A → H
  post : ∀ h a, 0 < read h (active a) → ∀ q,
    read (step h a) q = read h (prepend a q) / read h (active a)

variable (C : Controlled H A Q)
theorem right {x y : H} (he : C.read x = C.read y) (a : A)
    (hp : 0 < C.read x (C.active a)) :
    C.read (C.step x a) = C.read (C.step y a) := by
  have hq : 0 < C.read y (C.active a) := he ▸ hp
  exact funext fun q => by rw [C.post _ _ hp,C.post _ _ hq,he]

/-- On a zero-mass observation the update value is arbitrary. -/
theorem update :
    ∃ f : (Q → ℝ) → A → (Q → ℝ), ∀ x a, 0 < C.read x (C.active a) →
      f (C.read x) a = C.read (C.step x a) :=
  ⟨fun v a q => v (C.prepend a q) / v (C.active a),
    fun _ _ hp => funext fun q => (C.post _ _ hp q).symm⟩

theorem separates (s : H → M) (d : M → Q → ℝ) (hd : ∀ h, d (s h) = C.read h)
    {n : ℕ} (rep : Fin n → H) (hr : Function.Injective (C.read ∘ rep)) :
    Function.Injective (s ∘ rep) := by
  intro i j h
  apply hr
  exact (hd _).symm.trans ((congrArg d h).trans (hd _))

theorem memory {n b : ℕ} (s : H → Fin b → Bool) (d : (Fin b → Bool) → Q → ℝ)
    (hd : ∀ h, d (s h) = C.read h) (rep : Fin n → H)
    (hr : Function.Injective (C.read ∘ rep)) : n ≤ 2^b :=
  bits _ (separates C s d hd rep hr)

def success (rich tilt : Bool) : ℝ := if tilt then (if rich then 3/4 else 1/4) else 1
theorem reflex :
    (∀ rich,success rich true < success rich false) ∧
    ∀ s : Bool → M, ∀ d : M → Bool → ℝ, (∀ h,d (s h)=success h) → s false ≠ s true := by
  refine ⟨fun r => by cases r <;> norm_num [success],?_⟩
  intro s d hd h
  have he : success false true = success true true := by rw [←hd,←hd,h]
  norm_num [success] at he

/-- A is the complete sampled output including any resource transaction.
O includes the next public observation and survival mark. -/
def word (k : H → A → ℝ) (p : H → A → O → ℝ) (next : H → A → O → H) :
    H → List (A × O) → ℝ
  | _, [] => 1
  | h,(a,o)::w => k h a*p h a o*word k p next (next h a o) w

theorem lookup (k k' : H → A → ℝ) (p : H → A → O → ℝ) (next : H → A → O → H)
    (R : H → Prop) (matchK : ∀ h,R h → ∀ a,k h a = k' h a)
    (live : ∀ h,R h → ∀ a o,k h a*p h a o ≠ 0 → R (next h a o))
    (h : H) (hh : R h) (w : List (A × O)) :
    word k p next h w = word k' p next h w := by
  induction w generalizing h with
  | nil => rfl
  | cons v w ih =>
    obtain ⟨a,o⟩ := v
    rw [word,word,←matchK h hh]
    by_cases hz : k h a*p h a o = 0
    · simp [hz]
    rw [ih _ (live h hh _ _ hz)]

/-- Equal fair action and debit marginals do not force equal survival. -/
theorem marginal_gap :
    (∀ x : Bool, x = x) ∧ (∀ x : Bool, x ≠ !x) ∧ Function.Bijective Bool.not := by
  exact ⟨fun _ => rfl,fun x => by cases x <;> decide,
    (show Function.Involutive Bool.not from Bool.not_not).bijective⟩

end RenewableSelfRevision.HistoricalBasal.Canon
