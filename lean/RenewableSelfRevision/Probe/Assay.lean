import RenewableSelfRevision.Probe.Terminal

/-! A stroke consumes the assay component before processing. There are B+1
slots, including the unit needed to be ready at every completed return.
The working stock can reach zero inside a stroke. This is the component
account on histories with all other timing, work and rearming checks met. -/
noncomputable section
namespace RenewableSelfRevision.Probe.Assay
open Markov Markov.Law Reserve Filter Set
open scoped Classical

def process (p : ℝ) (hp : p ∈ Icc (0:ℝ) 1) : Law Unit Bool where
  dest _ _ := ()
  p _ a := if a then p else 1-p
  nn _ a := by cases a <;> simp [hp.1,sub_nonneg.mpr hp.2]
  total _ := by simp
  reach _ _ := .refl

def products (a : Bool) : ℝ := if a then 2 else 0
def packet (_ : Unit) (a : Bool) := [1-products a]

def returns (B : ℝ) (make : Bool → ℝ) (s : ℝ) : List Bool → Prop
  | [] => 1 ≤ s ∧ s ≤ B+1
  | a::w => 1 ≤ s ∧ s ≤ B+1 ∧ returns B make (min (B+1) (s-1+make a)) w

theorem ready {B s : ℝ} {make : Bool → ℝ} {w : List Bool} (h : returns B make s w) :
    1 ≤ s ∧ s ≤ B+1 := by
  cases w with
  | nil => exact h
  | cons => exact ⟨h.1,h.2.1⟩

variable {p B s : ℝ} (hp : p ∈ Icc (0:ℝ) 1)

theorem exact (B s : ℝ) (w : List Bool) :
    returns B products s w ↔ funded B (s-1) ((process p hp).book packet () w) := by
  induction w generalizing s with
  | nil =>
    simp only [returns,book,funded]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  | cons a w ih =>
    rw [returns,book]
    have hm : min (B+1) (s-1+products a) - 1 = min B (s-1-(1-products a)) := by
      rw [← min_sub_sub_right]; congr 1 <;> ring
    change _ ↔ funded B (s-1) ((1-products a)::(process p hp).book packet () w)
    rw [funded,← hm,← ih]
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨by linarith,by linarith,by linarith [(ready h3).1.trans (min_le_right ..)],h3⟩
    · rintro ⟨h1,h2,_,h3⟩
      exact ⟨by linarith,by linarith,h3⟩

theorem actual (T B x : ℝ) :
    (process p hp).probability (horizon T B) () (returns B products (B+1-B*x)) =
      scalar (process p hp) packet T B x () := by
  unfold scalar Duration.prob
  congr 1
  funext w
  rw [propext (exact hp _ _ _),show B+1-B*x-1 = B-B*x by ring]
  rfl

theorem final_component {B : ℝ} (hB : 0 ≤ B) :
    returns B products 1 [true] ∧ ¬ returns B products 1 [false] := by
  simp [returns,products]
  all_goals linarith

theorem without_contact
    (w : List Bool) (h : returns B (fun _ => 0) s w) : (w.length : ℝ) + 1 ≤ s := by
  induction w generalizing s with
  | nil => simpa using (ready h).1
  | cons a w ih =>
    have h' := (ih h.2.2).trans (min_le_right ..)
    rw [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem contact_test (w : List Bool) (hh : B < w.length) :
    ¬returns B (fun _ => 0) s w := by
  intro h
  linarith [without_contact w h,(ready h).2]

theorem once (h : 2 ≤ s) (h' : s ≤ B+1) (a : Bool) :
    returns B (fun _ => 0) s [a] := by
  rw [returns,returns]
  exact ⟨by linarith,h',le_min (by linarith) (by linarith),min_le_left ..⟩

theorem weight : (process p hp).weight () () = 1 := by
  simpa using (process p hp).weight_sum ()

theorem mean : Duration.mean (process p hp) () packet = 1-2*p := by
  simp [Duration.mean,Markov.Law.center,weight,row,net,packet,products]
  simp [process]
  ring

theorem moment_formula {S A : Type*} [Fintype S] [Fintype A] (Q : Law S A) (o : S)
    (L : S → A → List ℝ) :
    Duration.variance Q o L = ∑ i, ∑ a, Q.weight o i * Q.p i a *
      (Q.correct o (net L) i a)^2 := by
  rw [Duration.variance,Wiener.energy_real,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  simp only [Lower.lawMap,driver_single,vector,ContinuousLinearMap.id_apply,
    smul_eq_mul,mul_pow,Real.sq_sqrt (mul_nonneg (Q.weight_pos o i).le (Q.nn i a))]

theorem secondMoment : Duration.variance (process p hp) () packet = 1 := by
  rw [moment_formula]
  simp [weight,correct,net,packet,products]
  simp [process]
  ring

theorem fair :
    Duration.mean (process (1/2) (by constructor <;> norm_num)) () packet = 0 ∧
    Duration.variance (process (1/2) (by constructor <;> norm_num)) () packet = 1 := by
  rw [mean,secondMoment]
  norm_num
end RenewableSelfRevision.Probe.Assay
