import RenewableSelfRevision.Hardware.Wet

open Real Set MeasureTheory Finset
noncomputable section
namespace RenewableSelfRevision.Hardware.Interrupt

abbrev Pair := Option Bool × Option Bool

def split (x : Pair) : Bool :=
  match x with
  | (some a,some b) => a != b
  | _ => false

def live (h l : ℝ) (e : Bool) : Option Bool → ℝ
  | none => 0
  | some b => if b = e then h else l

def value (h l : ℝ) (x : Pair) := (live h l true x.1 + live h l false x.2)/2

def restrictOld (b : Bool) (x : Option Bool) := if x = some b then x else none
def keep (b : Bool) (x : Pair) := (restrictOld b x.1, restrictOld b x.2)

variable {h l U V δ ρ : ℝ}

theorem cell (hl : 0 ≤ l) (hh : l ≤ h) (x : Pair) :
    value h l x ≤ (h+l)/2 + (h-(h+l)/2) * (split x).toNat ∧
    value h l x ≤ h ∧ value h l (keep true x) ≤ (h+l)/2 ∧
    value h l (keep false x) ≤ (h+l)/2 := by
  obtain ⟨a,b⟩ := x
  rcases a with _|(_|_) <;> rcases b with _|(_|_) <;>
    norm_num [value,split,live,keep,restrictOld]
  all_goals repeat' first | constructor | linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def disagreement (a : Ω → Pair) := {ω | split (a ω)}

theorem ceiling {a : Ω → Pair} (hm : MeasurableSet (disagreement a))
    {s : ℝ} (hw : Integrable (fun ω => value h l (a ω)) μ)
    (hs : s ≤ δ + ∫ ω, value h l (a ω) ∂μ) (hl : 0 ≤ l) (hh : l ≤ h) :
    s ≤ δ+(h+l)/2 + (h-(h+l)/2)*μ.real (disagreement a) := by
  let D := disagreement a
  let gap := h-(h+l)/2
  have he : ∫ ω, value h l (a ω) ∂μ ≤
      ∫ ω, (h+l)/2 + D.indicator (fun _ => gap) ω ∂μ := by
    refine integral_mono hw ((integrable_const _).add ((integrable_const _).indicator hm)) ?_
    intro ω
    dsimp only
    have hu := (cell hl hh (a ω)).1
    by_cases hz : ω ∈ D
    · rw [indicator_of_mem hz]
      simpa [gap,show split (a ω) = true from hz] using hu
    rw [indicator_of_notMem hz]
    simpa [Bool.eq_false_iff.mpr (show ¬ split (a ω) from hz)] using hu
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hm),
    integral_const,measureReal_univ_eq_one,one_smul,integral_indicator_const _ hm,
    smul_eq_mul] at he
  dsimp only [D,gap] at he
  linarith

/-- Prefix costs have already been included. A disagreement requires
both branches to be live after the sign was allowed through. -/
theorem clutch {D K : Set Ω} (hK : MeasurableSet K) (hk : μ.real K = ρ)
    (hd : D ⊆ Kᶜ) {s S : ℝ} (he : s ≤ δ+U+(V-U)*μ.real D) (hv : U < V)
    (hs : S ≤ s) :
    (S-δ-U)/(V-U) ≤ μ.real D ∧ μ.real D ≤ 1-ρ ∧
    ρ ≤ 1-(S-U-δ)/(V-U) ∧ s ≤ δ+ρ*U+(1-ρ)*V := by
  have hh : μ.real D ≤ 1-ρ := by
    simpa [measureReal_compl hK,hk,measureReal_univ_eq_one] using
      (measureReal_mono (μ:=μ) hd)
  have he' : (S-δ-U)/(V-U) ≤ μ.real D :=
    (div_le_iff₀ (sub_pos.mpr hv)).mpr (by linarith)
  refine ⟨he',hh,?_,?_⟩
  · rw [show S-U-δ = S-δ-U by ring]; linarith
  linarith [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hv.le)]

theorem sharp (hh : l < h) (ρ : ℝ) :
    let U := (h+l)/2
    let V := h
    let s := ρ*value h l (some true,some true)+(1-ρ)*value h l (some true,some false)
    (s-U)/(V-U) = 1-ρ := by
  intro U V s
  rw [div_eq_iff (show V-U ≠ 0 by unfold V U;linarith)]
  simp [s,U,V,value,live];ring

theorem repeated (F : ℕ → ℝ) (hF : F 0 ≤ 1)
    (hm : ∀ i, F (i+1) ≤ F i)
    (hs : ∀ i, F (i+1) ≤ (δ+ρ*U+(1-ρ)*V)*F i)
    (hp : 0 ≤ δ+ρ*U+(1-ρ)*V) (n : ℕ) :
    F n ≤ (min 1 (δ+ρ*U+(1-ρ)*V))^n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ']
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (le_min zero_le_one hp))
    rcases le_total 1 (δ+ρ*U+(1-ρ)*V) with h|h
    · simpa [min_eq_left h] using hm n
    simpa [min_eq_right h] using hs n

end RenewableSelfRevision.Hardware.Interrupt
